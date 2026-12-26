"""Check live byte views, fold/closure evidence and both accumulator widths."""
from llbc import llbc_decls
from functools import partial
import json

from shared_range_rejections import _changes, _check_mutations, _statements
from validation_timing import TIMINGS


def _sites(document, root):
    source = document["translated"]
    functions = llbc_decls(source["fun_decls"])
    statements = _statements(functions, root)
    start, fold = [s["Call"] for s in statements if "Call" in s]
    call = fold["call"]["func"]["Regular"]
    closure = source["type_decls"][call["generics"]["types"][2]["Untagged"]["Adt"]["id"]]["Ok"]
    info = closure["src"]["Closure"]["info"]
    body = functions[info["closure_body"]["id"]]["body"]["Structured"]["body"]
    return statements, start, fold, call, closure, [s["kind"] for s in body["statements"]]


def _filter_sites(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    steps = _statements(functions, "naive_num_chars")
    _, apply, count = [s["Call"] for s in steps if "Call" in s]
    call = apply["call"]["func"]["Regular"]
    closure = table["type_decls"][call["generics"]["types"][1]["Untagged"]["Adt"]["id"]]["Ok"]
    callback = closure["src"]["Closure"]["info"]["closure_body"]["id"]
    body = functions[callback]["body"]["Structured"]["body"]
    steps = [s["kind"] for s in body["statements"]]
    shift, compare = [s["Assign"][1]["BinaryOp"] for s in steps
                      if "Assign" in s and "BinaryOp" in s["Assign"][1]]
    return apply, count, call, closure, steps, shift, compare


def _filter_mutations(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    apply, count, call, closure, steps, shift, compare = _filter_sites(document)
    target = count["call"]["func"]["Regular"]["kind"]["Fun"]
    method = functions[target]["src"]["TraitImpl"]
    iterator = table["trait_impls"][method["impl_ref"]["id"]]["Ok"]
    slot = iterator["methods"][method["item_id"]]["skip_binder"]
    witness = call["generics"]["trait_refs"][1]
    copy = next(s["Assign"][1]["Use"][0]["Copy"] for s in steps
                if "Assign" in s and "Copy" in s["Assign"][1].get("Use", [{}])[0])
    return {
        "byte iterator requires standard dispatch": (
            ("filter-rank", witness, "regions", []),
            ("count-dispatch", slot, "id", call["kind"]["Fun"]),
            ("count-reuse", method, "reuses_default", True),
        ),
        "byte iterator needs the matching local FnMut implementation": (
            ("filter-binder", closure["src"]["Closure"]["info"]["signature"], "regions", []),
        ),
        "expected a closed immutable byte slice consumer": (
            ("filter-loan", count["call"]["args"][0]["Move"]["kind"], "Local", 3),
            ("filter-unwind", apply["on_unwind"]["statements"][-1], "kind", "Return"),
        ),
        "byte filter requires a byte comparison with an optional checked shift": (
            ("filter-deref", copy, 1, None),
            ("filter-wrap", shift, 0, {"Shr": "Wrap"}),
            ("filter-width", shift[2]["Const"]["Untagged"]["kind"]["Integer"]["Signed"], 1, "8"),
            ("filter-limit", compare[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"], 1, "256"),
        ),
    }


def _mutations(document, group):
    table = document["translated"]
    steps, start, fold, call, closure, body = _sites(document, "naive_count")
    method = table["fun_decls"][call["kind"]["Fun"]]["Ok"]["src"]["TraitImpl"]
    iterator = table["trait_impls"][method["impl_ref"]["id"]]["Ok"]
    witness = call["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]
    function = table["trait_impls"][witness["kind"]["TraitImpl"]["id"]]["Ok"]
    capture = [s["Assign"][1]["Ref"] for s in steps if "Assign" in s and "Ref" in s["Assign"][1]][1]
    projected = next(s["Assign"][1]["Use"][0]["Move"] for s in body
                     if "Assign" in s and s["Assign"][1].get("Use", [None, None])[1] == "No")
    addition = next(s["Assign"][1]["BinaryOp"] for s in body
                    if "Assign" in s and s["Assign"][1].get("BinaryOp", [None])[0] == {"Add": "Panic"})
    edits = {
        "byte iterator requires standard dispatch": (
            ("iter-dispatch", iterator["methods"][method["item_id"]]["skip_binder"], "id", 0),
            ("fold-signature", method, "reuses_default", True),
            ("instantiation", witness["trait_decl_ref"], "id", method["trait_ref"]["id"]),
            ("region", start["call"]["func"]["Regular"]["generics"]["regions"][0],
             "Body", 4294967295),
        ),
        "byte iterator needs the matching local FnMut implementation": (
            ("environment", closure["kind"]["Struct"][0]["ty"]["Untagged"]["Ref"], 2, "Mut"),
            ("callback", function["methods"][0]["skip_binder"], "id", call["kind"]["Fun"]),
        ),
        "expected a closed immutable byte slice consumer": (
            ("capture", capture, "kind", "Mut"),
            ("cleanup", fold["on_unwind"]["statements"][-1], "kind", "Return"),
        ),
        "byte fold requires a checked scalar predicate addition": (
            ("projection", projected["kind"]["Projection"][1], "Field", [None, 1]),
            ("overflow", addition, 0, {"Add": "Wrap"}),
        ),
    }
    for reason, changes in _filter_mutations(document).items():
        edits[reason] = (*edits.get(reason, ()), *changes)
    if group is None:
        return edits.keys()
    return _changes(edits[group])


def verify(root, env, folder, llbc, bindings, emitter):
    folder.mkdir()
    document = json.loads(llbc.read_bytes())
    for diagnostic in _mutations(document, None):
        _check_mutations(root, env, folder, llbc, bindings, partial(_mutations, group=diagnostic),
                         emitter=emitter, kind="byte fold", diagnostic=diagnostic)
    # Make both counters near overflow and invert the predicate. This catches
    # a dropped initial value, hard-coded equality, or a widened u32 addition.
    for name, limit in (("naive_count", 2**64), ("naive_count_32", 2**32)):
        _, _, fold, _, _, body = _sites(document, name)
        fold["call"]["args"][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = str(limit - 2)
        comparison = next(s["Assign"][1]["BinaryOp"] for s in body
                          if "Assign" in s and s["Assign"][1].get("BinaryOp", [None])[0] == "Eq")
        comparison[0] = "Ne"
    # Make the filter compare a truncated left shift. Check all possible
    # byte values against an independent masked expression.
    *_, shift, compare = _filter_sites(document)
    shift[0] = {"Shl": "Panic"}
    shift[2]["Const"]["Untagged"]["kind"]["Integer"]["Signed"][1] = "5"
    compare[0] = "Ge"
    compare[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = "128"
    changed, output = folder / "near-limit.llbc", folder / "near-limit.mjs"
    changed.write_text(json.dumps(document))
    TIMINGS.run([emitter, changed, output, bindings], cwd=root, env=env, check=True, timeout=30)
    TIMINGS.run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        const { naive_count, naive_count_32, naive_num_chars } = await import(process.argv[1]);
        for (let b = 0; b < 256; b++) {
            assert.equal(naive_num_chars(Uint8Array.of(b)), Number(((b << 5) & 255) >= 128));
        }
        for (const [count, max] of [[naive_count, (1n << 64n) - 1n], [naive_count_32, 0xffffffff]]) {
            assert.equal(count(Uint8Array.of(1, 2, 1), 1), max);
            assert.throws(() => count(Uint8Array.of(1, 2, 3), 1), {message: "Rust panic"});
        }
    """, output], cwd=root, env=env, check=True, timeout=30)
