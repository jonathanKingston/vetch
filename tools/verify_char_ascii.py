"""Cross-check shared ASCII predicates and challenge method and receiver identity."""

from llbc import llbc_decls, llbc_path
from functools import partial
import json
import subprocess

from shared_range_rejections import _changes, _check_mutations, _statements
from validation_timing import TIMINGS


def _mutations(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    steps = _statements(functions, "ascii")
    site, = (s["Call"] for s in steps if "Call" in s)
    borrow, = (s["Assign"][1]["Ref"] for s in steps if "Assign" in s)
    call = site["call"]
    method = call["func"]["Regular"]
    idx = method["kind"]["Fun"]
    declaration = functions[idx]
    impostor, = (f["def_id"] for f in functions if f and f["item_meta"]["is_local"]
                 and llbc_path(f["item_meta"]["name"])[-1] == {"Ident": ["is_ascii", 0]})
    path = llbc_path(declaration["item_meta"]["name"])
    yield from _changes((
        ("diagnostic", declaration["item_meta"], "diagnostic_item", None),
        ("impostor", method["kind"], "Fun", impostor),
        ("indexed-name", path[-1]["Ident"], 0, "is_ascii_digit"),
        ("owner", declaration["src"]["InherentImpl"], "self_ty", site["dest"]["ty"]),
        ("signature", declaration["signature"], "is_unsafe", True),
        ("borrow", borrow["place"]["kind"], "Local", 0),
        ("metadata", borrow, "ptr_metadata", {"Move": site["dest"]}),
        ("receiver", call["args"][0]["Move"]["kind"], "Local", 1),
        ("region", method["generics"]["regions"][0], "Body", 1000),
        ("safety", call, "safety", "Unsafe"),
        ("cleanup", site["on_unwind"]["statements"][0], "kind", {"StorageDead": 0}),
    ))


def _mask_mutations(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    steps = _statements(functions, "edges")
    guard = steps[5]["Switch"]
    dead = guard["branches"][1]["statements"]
    copy = steps[11]["Assign"][1]["Use"][0]["Copy"]
    shift = steps[14]["Assign"][1]["BinaryOp"]
    masked = steps[16]["Assign"][1]["BinaryOp"]
    gid = masked[1]["Read"]["kind"]["Global"]["id"]
    declaration = table["global_decls"][gid]["Ok"]
    init_id = declaration["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"]
    init = functions[init_id]
    literal = init["body"]["Structured"]["body"]["statements"][1]["kind"]["Assign"][1]["Use"][0]
    yield from _changes((
        ("unguarded-arm", guard["data"], "fallback", 1),
        ("reversed-arms", guard, "branches", guard["branches"][::-1]),
        ("effect", dead[2], "kind", steps[4]),
        ("impostor-receiver", steps[3]["Assign"][1]["Ref"]["place"]["kind"], "Local", 7),
        ("copy-char", copy, 1, {}),
        ("shift-input", shift[2]["Move"]["kind"], "Local", 4),
        ("unchecked", shift[0], "Shl", "UB"),
        ("non-unit", shift[1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"], 1, "2"),
        ("operation", masked, 0, "BitOr"),
        ("predicate", steps[18]["Assign"][1]["BinaryOp"], 0, "Eq"),
        ("static", declaration, "global_kind", "Static"),
        ("stale-init", init["src"]["GlobalInitializer"], "id", gid + 1),
        ("unsafe-init", init["signature"], "is_unsafe", True),
        ("oversize", literal["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"], 1, str(1 << 128)),
    ))


def verify(root, env, temp, extract, reject):
    """Compare direct, negated and short-circuit ASCII calls over all Rust chars."""
    work = temp / "char-ascii"
    work.mkdir()
    source = root / "tools/char_ascii.rs"
    emitter = root / "target/emitter/debug/llbc-emit-js"
    names = ("ascii", "non_ascii", "letter", "edges", "any_ascii", "empty", "composed")
    cases = (*names, "borrowed", "impostor", "reborrow", "unguarded", "reversed", "other_branch")
    run = partial(TIMINGS.run, cwd=root, env=env, check=True, timeout=60)
    bindings = work / "exports.json"
    bindings.write_text(json.dumps({"export_only": names}))
    host = extract("char_ascii", source=source, start_from=cases)
    wasm = extract("char_ascii-wasm", source=source, start_from=cases,
                   rust_flags=("--target=wasm32-unknown-unknown",))
    modules = [llbc.with_suffix(".mjs") for llbc in (host, wasm)]
    for llbc, module in zip((host, wasm), modules):
        run([emitter, llbc, module, bindings])

    native = work / "native"
    run(["rustc", "--edition=2024", "--cfg", "test", "-C", "overflow-checks=on", source, "-o", native])
    run(["node", "tools/char_ascii.mjs", *modules], input=run([native], stdout=subprocess.PIPE).stdout)

    diagnostic = "expected a closed character predicate"
    _check_mutations(root, env, work, host, bindings, _mutations, kind="ASCII", diagnostic=diagnostic)
    _check_mutations(root, env, work, host, bindings, _mask_mutations, kind="mask", diagnostic=diagnostic)
    for name, reason in (
        ("borrowed", "scalar Core refuses statement/effect"),
        ("impostor", diagnostic),
        ("reborrow", diagnostic),
        ("unguarded", diagnostic),
        ("reversed", diagnostic),
        ("other_branch", diagnostic),
    ):
        selection = work / f"{name}.json"
        selection.write_text(json.dumps({"export_only": [name]}))
        negative = work / f"{name}.llbc"
        negative.write_bytes(host.read_bytes())
        reject(negative, reason, selection)
