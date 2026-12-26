"""Check that public array reads retain their LLBC type and dispatch evidence."""

from llbc import llbc_decls
import json

from shared_range_rejections import _changes, _check_mutations, _statements


def _loop(rows):
    body, = (k["Loop"] for k in rows if "Loop" in k)
    return [s["kind"] for s in body["statements"]]


def _mutations(document):
    functions = llbc_decls(document["translated"]["fun_decls"])
    indexed = _statements(functions, "indexed")
    total = _statements(functions, "total")
    weighted = _statements(functions, "weighted_slice")
    borrow, = (k["Assign"][1]["Ref"] for k in indexed if "Assign" in k and "Ref" in k["Assign"][1])
    index, = (k["Call"] for k in indexed if "Call" in k)
    into, = (k["Call"] for k in total if "Call" in k)
    vec_args = into["call"]["func"]["Regular"]["generics"]["types"]
    element, = index["call"]["func"]["Regular"]["generics"]["types"]
    match, = (k["Switch"] for k in _loop(total) if "Switch" in k)
    iterate, _, _, length = (k["Call"] for k in weighted if "Call" in k)
    projection, item, *_ = (k["Assign"][1]["Use"][0]["Copy"] for k in _loop(weighted)
                            if "Assign" in k and "Use" in k["Assign"][1] and "Copy" in k["Assign"][1]["Use"][0])
    multiply, add = (k["Assign"][1]["BinaryOp"] for k in _loop(weighted)
                     if "Assign" in k and "BinaryOp" in k["Assign"][1])

    yield from _changes((
        ("metadata", borrow["ptr_metadata"]["Read"]["kind"]["Projection"], 1, "Deref"),
        ("cleanup", index["on_unwind"]["statements"][0], "kind", "Return"),
        ("index-element", element["Untagged"]["Scalar"]["Integer"], "Unsigned", "U8"),
        ("allocator", vec_args, 1, vec_args[0]),
        ("absence", match["branches"][0]["statements"][0], "kind", {"Continue": 0}),
        ("tuple-index", projection[0]["kind"]["Projection"][1]["Field"], 1, 1),
        ("reference-copy", item, 1, projection[1]),
        ("overflow", multiply[0], "Mul", "Wrap"),
        ("accumulator", add, 0, {"Sub": "Panic"}),
        ("length", length["call"]["func"], "Regular", iterate["call"]["func"]["Regular"]),
    ))


def verify_word_observations(root, env, llbc):
    folder = llbc.parent / "shared-word-observations"
    folder.mkdir()
    bindings = folder / "bindings.json"
    bindings.write_text(json.dumps({"export_only": ["indexed", "total", "weighted_slice"]}))
    _check_mutations(root, env, folder, llbc, bindings, _mutations,
                     kind="observation", diagnostic="unsupported borrowed numeric slice or vector observation")
