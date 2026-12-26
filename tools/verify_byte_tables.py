"""Challenge immutable byte-table witnesses on both real target layouts."""
from llbc import llbc_decls
from functools import partial
import json
import subprocess

from shared_range_rejections import _changes, _check_mutations, _statements
from test_validation import require_rejection
from validation_timing import TIMINGS


def _edits(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    impls = llbc_decls(table["trait_impls"])
    traits = llbc_decls(table["trait_decls"])
    read = _statements(functions, "unhex")
    helper = _statements(functions, "parse_hex")
    global_ref = read[2]["Assign"][1]["Use"][0]["Read"]["kind"]["Global"]
    item = table["global_decls"][global_ref["id"]]["Ok"]
    init = functions[item["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"]]
    fill = [s["kind"] for s in init["body"]["Structured"]["body"]["statements"]]
    loop = [s["kind"] for s in fill[10]["Loop"]["statements"]]
    body = [s["kind"] for s in loop[4]["Switch"]["branches"][0]["statements"]]
    repeat = fill[5]["Call"]["call"]["func"]["Regular"]
    clone = repeat["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]
    copy = fill[13]["Assign"][1]["Use"][0]["Copy"][1]["Untagged"]
    mutate = body[15]["Call"]["call"]
    index = functions[mutate["func"]["Regular"]["kind"]["Fun"]]["src"]["TraitImpl"]
    slice_impl = mutate["func"]["Regular"]["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    terminal = slice_impl["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]
    methods = impls[terminal["kind"]["TraitImpl"]["id"]]["methods"]
    clone_trait = traits[clone["trait_decl_ref"]["id"]]
    first_limit = helper[12]["Assign"][1]["BinaryOp"][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
    # Each group requires a specific, ordinary compiler refusal and no outputs.
    return {
        "constant byte lookup requires an immutable local array initializer": (
            ("not-const", item, "global_kind", {"Static": {"is_mut": False, "is_safe": True, "is_thread_local": False}}),
            ("initializer", init["src"]["GlobalInitializer"], "id", global_ref["id"] + 1),
            ("error", init["item_meta"], "has_errors", True),
        ),
        "constant byte lookup requires a closed checked u8 index": (
            ("mutable-read", read[10]["Assign"][1]["Ref"], "kind", "Mut"),
            ("byte-copy", read[5]["Assign"][1]["Use"][0]["Copy"], 1, None),
            ("unwind", body[15]["Call"]["on_unwind"]["statements"][0], "kind", "UnwindResume"),
        ),
        "constant byte table requires a bounded complete private fill": (
            ("bound", loop[3]["Assign"][1]["BinaryOp"], 0, "Le"),
            ("step", body[19]["Assign"][1]["BinaryOp"][2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"], 1, "2"),
            ("write", body[16]["Assign"][0]["kind"]["Projection"][0]["kind"], "Local", 12),
            ("borrow", mutate["args"][0]["Move"]["kind"], "Local", 1),
            ("clone", repeat["generics"], "trait_refs", []),
        ),
        "constant byte table requires standard Copy, Clone and repeat": (
            ("repeat", functions[repeat["kind"]["Fun"]]["item_meta"]["attr_info"], "public", False),
            ("array-copy", impls[copy["kind"]["TraitImpl"]["id"]], "implied_trait_refs", []),
        ),
        "constant byte table requires indexed, error-free declarations": (
            ("clone-binder", clone_trait["methods"][0], "params", {}),
            ("trait-slot", methods, 3, methods[5]),
            ("dispatch", impls[index["impl_ref"]["id"]]["item_meta"], "opacity", "Transparent"),
        ),
        "fixed array requires the standard array and slice Index implementations": (
            ("inheritance", impls[index["impl_ref"]["id"]], "implied_trait_refs", []),
            ("slice-inheritance", impls[slice_impl["id"]], "implied_trait_refs", []),
            ("unsafe", functions[methods[5]["skip_binder"]["id"]]["signature"], "is_unsafe", True),
        ),
        "constant byte table requires a closed safe byte computation": (
            ("helper-copy", helper[12]["Assign"][1]["BinaryOp"][2]["Copy"], 1, None),
            ("helper-local", helper[1], "StorageLive", 0),
        ),
        # Lower the first test from '0' to zero. A subtraction now underflows
        # in the initializer and must reject even if that byte is never read.
        "constant byte table helper can trap": (("trap", first_limit, 1, "0"),),
    }


def _group(document, reason):
    yield from _changes(_edits(document)[reason])


def _missing_copy(document):
    # A missing map entry must produce a normal refusal, never a Rust panic.
    table = document["translated"]
    steps = _statements(llbc_decls(table["fun_decls"]), "unhex")
    copy = steps[5]["Assign"][1]["Use"][0]["Copy"][1]["Untagged"]
    trait = table["trait_decls"][copy["trait_decl_ref"]["id"]]["Ok"]
    del trait["src"]
    yield "missing-copy-source"


def _literal_edits(document):
    table = document["translated"]
    steps = _statements(llbc_decls(table["fun_decls"]), "values")
    item = table["global_decls"][steps[2]["Assign"][1]["Use"][0]["Read"]["kind"]["Global"]["id"]]["Ok"]
    init = table["fun_decls"][item["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"]]["Ok"]
    aggregate = init["body"]["Structured"]["body"]["statements"][1]["kind"]["Assign"][1]["Aggregate"]
    yield from _changes((
        ("truncated", aggregate, 1, aggregate[1][:-1]),
        ("out-of-range", aggregate[1][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"], 1, "256"),
    ))


def verify(root, bundle, env, temp, emitter, extraction_arities):
    harness = root / "tools/crate-parity"
    run = partial(TIMINGS.run, cwd=harness, env=env, check=True, timeout=60)
    extract = [bundle / "charon", "cargo", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast"]
    wasm = temp / "vsimd-wasm.llbc"
    bindings = temp / "vsimd.json"
    path = "vsimd::hex::unhex"
    run([*extract, f"--start-from={path}", f"--dest-file={wasm}", "--", "--lib",
         "-p", "vsimd", "--locked", "--offline", "--target=wasm32-unknown-unknown"])
    if extraction_arities(wasm, "vsimd", [path]) != {"unhex": 1}:
        raise ValueError("Unexpected wasm32 unhex signature")
    run([emitter, wasm, temp / "vsimd-wasm.mjs", bindings])
    for suffix, width in (("", 8), ("-wasm", 4)):
        folder = temp / f"byte-tables{suffix}"
        folder.mkdir()
        llbc = temp / f"vsimd{suffix}.llbc"
        document = json.loads(llbc.read_bytes())
        target, = document["translated"]["target_information"]
        if target["value"]["target_pointer_size"] != width:
            raise ValueError(f"Unexpected target for {llbc.name}")
        for reason in _edits(document):
            _check_mutations(root, env, folder, llbc, bindings, partial(_group, reason=reason),
                             emitter=emitter, kind="constant byte table", diagnostic=reason)

        _check_mutations(root, env, folder, llbc, bindings, _missing_copy,
                         emitter=emitter, kind="Copy trait", diagnostic="readonly leaf requires exact primitive u8 Copy provenance")

        # A semantic edit to LLBC, with Rust source text intentionally unchanged.
        helper = _statements(llbc_decls(document["translated"]["fun_decls"]), "parse_hex")
        sentinel, = (s["Assign"][1]["Use"][0]["Const"] for s in helper if "Assign" in s
                     and "Const" in s["Assign"][1].get("Use", [{}])[0])
        if sentinel["Untagged"]["kind"]["Integer"]["Unsigned"] != ["U8", "255"]:
            raise ValueError("Unexpected unhex sentinel")
        sentinel["Untagged"]["kind"]["Integer"]["Unsigned"][1] = "211"
        changed = folder / "changed.llbc"
        changed.write_text(json.dumps(document))
        run([emitter, changed, temp / f"changed{suffix}.mjs", bindings])

        # Literal arrays, byte strings, a shorter generated table and actual
        # static/ref-to-promoted controls share one isolated Charon extraction.
        fixture = folder / "tables.llbc"
        flags = ["--target=wasm32-unknown-unknown"] if suffix else []
        run([bundle / "charon", "rustc", *extract[2:], f"--dest-file={fixture}", "--",
             "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on", *flags, "byte_tables.rs"])
        config = folder / "bindings.json"
        config.write_text(json.dumps({"export_only": ["generated", "values", "bytes"]}))
        run([emitter, fixture, temp / f"tables{suffix}.mjs", config])
        _check_mutations(root, env, folder, fixture, config, _literal_edits,
                         emitter=emitter, kind="literal table", diagnostic="constant byte lookup requires an immutable local array initializer")
        for name, reason in (("promoted", "constant byte lookup requires an immutable local array initializer"),
                             ("static_read", "scalar Core refuses statement/effect")):
            config.write_text(json.dumps({"export_only": [name]}))
            output = folder / f"{name}.mjs"
            refused = subprocess.run([emitter, fixture, output, config], cwd=root, env=env,
                                     timeout=30, capture_output=True, text=True)
            require_rejection(refused, name, diagnostic=reason)
            if output.exists() or output.with_suffix(".d.mts").exists():
                raise AssertionError(f"Refused {name} published outputs")
