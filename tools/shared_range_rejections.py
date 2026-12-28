"""Replay checked range loops on wasm32 and challenge erased iterator evidence."""

from llbc import llbc_decls, llbc_path
from functools import partial
import json
import subprocess

from test_validation import require_rejection


def _statements(functions, name):
    decl, = (f for f in functions if f and f["item_meta"]["is_local"]
             and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": [name, 0]})
    return [s["kind"] for s in decl["body"]["Structured"]["body"]["statements"]]


def _mutations(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])

    def callee(call):
        return functions[call["call"]["func"]["Regular"]["kind"]["Fun"]]

    setup = _statements(functions, "sum")
    fields = next(k["Assign"][1]["Aggregate"] for k in setup
                  if "Assign" in k and "Aggregate" in k["Assign"][1])
    range_decl = table["type_decls"][fields[0]["Adt"][0]["id"]]["Ok"]
    create = next(k["Call"] for k in _statements(functions, "count_inclusive") if "Call" in k)
    into = next(k["Call"] for k in setup if "Call" in k)
    loop = next(k["Loop"]["statements"] for k in setup if "Loop" in k)
    body = [s["kind"] for s in loop]
    borrow, reborrow = (k["Assign"][1]["Ref"] for k in body
                        if "Assign" in k and "Ref" in k["Assign"][1])
    advance = next(k["Call"] for k in body if "Call" in k)
    generic = advance["call"]["func"]["Regular"]["generics"]
    slot = callee(advance)["src"]["TraitImpl"]
    implementation = table["trait_impls"][slot["impl_ref"]["id"]]["Ok"]
    step = generic["trait_refs"][0]["skip_binder"]["Untagged"]
    match = next(k["Switch"] for k in body if "Switch" in k)
    some = next(k["Assign"][1]["Use"][0]["Copy"][0] for k in body
                if "Assign" in k and "Use" in k["Assign"][1] and "Copy" in k["Assign"][1]["Use"][0])

    yield from _changes((
        ("fields", range_decl["kind"]["Struct"][0], "name", "end"),
        ("inclusive", callee(create)["item_meta"], "lang_item", None),
        ("into-iterator", callee(into)["src"]["TraitImpl"], "reuses_default", True),
        ("dispatch", implementation["methods"][slot["item_id"]]["skip_binder"],
         "id", callee(into)["def_id"]),
        ("step", step["kind"]["TraitImpl"], "id", slot["impl_ref"]["id"]),
        ("width", generic["types"], 0, {"Untagged": {"Scalar": {"Integer": {"Signed": "I32"}}}}),
        ("loan", reborrow, "kind", "Shared"),
        ("cleanup", advance["on_unwind"]["statements"][-1], "kind", "Return"),
        ("option", match["data"]["branches"][0], 1, 1),
        ("break", match["branches"][0]["statements"][0], "kind", {"Break": 1}),
        ("projection", some["kind"]["Projection"][1], "Field", [0, 0]),
    ))

    # Even a read-only observation prevents erasing the private iterator.
    loop.insert(body.index({"Switch": match}) + 1, {"kind": {"PlaceMention": borrow["place"]}})
    yield "extra-use"


def _adapter_mutations(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    rev = next(k["Call"] for k in _statements(functions, "reversed") if "Call" in k)
    step = next(k["Call"] for k in _statements(functions, "stepped") if "Call" in k)
    calls = [k["Call"] for k in _statements(functions, "countdown_positions") if "Call" in k]
    reverse = rev["call"]["func"]["Regular"]
    proofs = reverse["generics"]["trait_refs"]
    back = proofs[1]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    implementation = table["trait_impls"][back["id"]]["Ok"]
    slot = functions[reverse["kind"]["Fun"]]["src"]["TraitDefault"]
    adapter = table["type_decls"][step["dest"]["ty"]["Untagged"]["Adt"]["id"]]["Ok"]
    enumerator = calls[1]["call"]["func"]["Regular"]
    yield from _changes((
        ("rev-default", slot, "item_id", 0),
        ("rev-evidence", proofs, 1, proofs[0]),
        ("next-back", implementation, "is_negative", True),
        ("step-adapter", adapter, "kind", {"Struct": []}),
        ("stride-width", step["call"]["args"][1]["Move"]["ty"]["Untagged"],
         "Scalar", {"Integer": {"Unsigned": "U32"}}),
        ("enumerate", enumerator["kind"], "Fun", reverse["kind"]["Fun"]),
    ))


def _changes(edits):
    for label, obj, key, replacement in edits:
        old = obj[key]
        if old == replacement:
            raise AssertionError(f"LLBC mutation {label} no longer changes its witness")
        obj[key] = replacement
        yield label
        obj[key] = old


def _check_mutations(root, env, folder, source, bindings, mutations, *,
                     kind="range", diagnostic="unsupported integer range iterator", emitter=None, diagnostics=None):
    emitter = emitter or root / "target/emitter/debug/llbc-emit-js"
    document = json.loads(source.read_bytes())
    for label in mutations(document):
        changed = folder / "bad.llbc"
        changed.write_text(json.dumps(document, separators=(",", ":")))
        output = folder / f"bad-{label}.mjs"
        refusal = subprocess.run([emitter, changed, output, bindings], cwd=root, env=env,
                                 timeout=30, capture_output=True, text=True)
        require_rejection(refusal, f"{kind} {label}", diagnostic=(diagnostics or {}).get(label, diagnostic))
        if output.exists() or output.with_suffix(".d.mts").exists():
            raise AssertionError(f"Refused {kind} {label} published outputs")


def verify_range_adapters(root, env, temp):
    folder = temp / "shared-range-adapters"
    folder.mkdir()
    bindings = folder / "bindings.json"
    bindings.write_text(json.dumps({"export_only": ["reversed", "stepped", "countdown_positions"]}))
    _check_mutations(root, env, folder, temp / "iterators.llbc", bindings, _adapter_mutations)


def verify_shared_ranges(root, bundle, env, temp):
    """Use the host extraction and native oracle already built by verify_ranges."""
    folder = temp / "shared-ranges"
    folder.mkdir()
    module = folder / "wasm.mjs"
    llbc = folder / "wasm.llbc"
    emitter = root / "target/emitter/debug/llbc-emit-js"
    bindings = root / "bindings.json"
    run = partial(subprocess.run, cwd=root, env=env, timeout=30, check=True)
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--", "--crate-type=lib",
         "--edition=2024", "--target=wasm32-unknown-unknown", "-C", "overflow-checks=on",
         "--out-dir", folder, root / "tools/ranges.rs"])
    run([emitter, llbc, module, bindings])
    run(["node", "tools/ranges.mjs", temp / "ranges-native", module])

    _check_mutations(root, env, folder, temp / "ranges.llbc", bindings, _mutations)
