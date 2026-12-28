"""Verify immutable static byte windows on the complete u8 domain."""

from llbc import llbc_decls
from functools import partial
import json

from shared_range_rejections import _changes, _check_mutations, _statements
from validation_timing import TIMINGS

WINDOWS = "static text lookup requires bounded valid UTF-8 windows for every byte"


def _table(document):
    source = document["translated"]
    steps = _statements(llbc_decls(source["fun_decls"]), "percent_encode_byte")
    table_id = steps[19]["Assign"][1]["Ref"]["place"]["kind"]["Global"]["id"]
    item = source["global_decls"][table_id]["Ok"]
    constructor = item["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"]
    initializer = source["fun_decls"][constructor]["Ok"]
    rows = initializer["body"]["Structured"]["body"]["statements"]
    fields = rows[2]["kind"]["Assign"][1]["Aggregate"][1]
    literals = [field["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"] for field in fields]
    if len(literals) != 768 or any(width != "U8" for width, _ in literals):
        raise ValueError("Expected 256 three-byte entries from the registry package")
    return steps, item, initializer, literals


def _cases(document):
    source = document["translated"]
    steps, item, init, data = _table(document)
    read = steps[33]["Call"]["call"]["func"]["Regular"]
    index = read["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    terminal = index["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    methods = source["trait_impls"][terminal["id"]]["Ok"]["methods"]
    decode = steps[38]["Call"]["call"]["func"]["Regular"]
    convert = source["fun_decls"][decode["kind"]["Fun"]]["Ok"]
    width = steps[27]["Assign"][1]["BinaryOp"][2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
    return {
        "static text lookup requires a private immutable byte literal": (
            ("mutability", item["global_kind"]["Static"], "is_mut", True),
            ("size", item, "size", None),
            ("owner", init["src"]["GlobalInitializer"], "id", item["def_id"] + 1),
        ),
        "static text lookup requires a checked byte range and a direct shared read": (
            ("wrapping", steps[9]["Assign"][1]["BinaryOp"][0], "Mul", "Wrap"),
            ("borrow", steps[20]["Assign"][1]["Ref"], "kind", "Mut"),
            ("metadata", steps[37]["Assign"][1]["Ref"]["ptr_metadata"]["Read"]["kind"]["Projection"][0]["kind"],
             "Local", 9),
        ),
        "fixed array requires the standard array and slice Index implementations": (
            ("terminal", methods[4]["skip_binder"], "id", methods[2]["skip_binder"]["id"]),
        ),
        "static text lookup requires the standard borrowed UTF-8 conversion": (
            ("intrinsic", convert["item_meta"], "diagnostic_item", None),
            ("result-lifetime", convert["signature"]["output"]["Untagged"]["Ref"], 0, "Static"),
            ("signature", convert["signature"], "is_unsafe", False),
        ),
        WINDOWS: (
            ("out-of-bounds-last", width, 1, "4"),
            ("invalid-last", data[-1], 1, "255"),
        ),
    }


def _mutations(document, reason):
    yield from _changes(_cases(document)[reason])
    if reason == WINDOWS:
        # The entire byte array is valid UTF-8. The first two entries split one scalar.
        _, _, _, data = _table(document)
        data[2][1], data[3][1] = "194", "163"
        bytes(int(n) for _, n in data).decode("utf-8")
        yield "split-codepoint"


def verify(root, bundle, env, temp, emitter, extraction_arities):
    run = partial(TIMINGS.run, cwd=root / "tools/crate-parity", env=env, check=True, timeout=60)
    wasm = temp / "percent-encoding-wasm.llbc"
    bindings = temp / "percent-encoding.json"
    path = "percent_encoding::percent_encode_byte"
    run([bundle / "charon", "cargo", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
         f"--start-from={path}", f"--dest-file={wasm}", "--", "--lib", "-p", "percent-encoding",
         "--locked", "--offline", "--target=wasm32-unknown-unknown"])
    if extraction_arities(wasm, "percent-encoding", [path]) != {"percent_encode_byte": 1}:
        raise ValueError("Unexpected percent_encode_byte signature")
    run([emitter, wasm, temp / "percent-encoding-wasm.mjs", bindings])
    _verify_captures(root, env, temp, emitter, run, bindings)


def _verify_captures(root, env, temp, emitter, run, bindings):
    for suffix, width in (("", 8), ("-wasm", 4)):
        llbc = temp / f"percent-encoding{suffix}.llbc"
        document = json.loads(llbc.read_bytes())
        target, = document["translated"]["target_information"]
        if target["value"]["target_pointer_size"] != width:
            raise ValueError(f"Unexpected target for {llbc.name}")
        folder = temp / f"text-windows{suffix}"
        folder.mkdir()
        for reason in _cases(document):
            _check_mutations(root, env, folder, llbc, bindings, partial(_mutations, reason=reason),
                             emitter=emitter, kind="static UTF-8 table", diagnostic=reason)

        # Preserve the original Rust source text. Only the typed initializer changes.
        _, _, _, data = _table(document)
        replacement = '€é!\0"\\字'.encode("utf-8")
        for literal, byte in zip(data[:12], replacement, strict=True):
            literal[1] = str(byte)
        modified = folder / "utf8.llbc"
        modified.write_text(json.dumps(document))
        run([emitter, modified, temp / f"utf8-windows{suffix}.mjs", bindings])
