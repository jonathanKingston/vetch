"""Challenge guarded bitmap and byte trie operations on actual dependency LLBC."""

from llbc import llbc_decls, llbc_path
import json

from shared_range_rejections import _changes
from verify_trie_tables import digits, edits as table_edits, payload, slots, unsigned


def _edits(doc, root):
    table = doc["translated"]
    body = root["body"]["Structured"]
    top = [s["kind"] for s in body["body"]["statements"]]
    switch = top[8]["Switch"]
    branch = switch["branches"][1]
    steps = [s["kind"] for s in branch["statements"]]

    def call(i):
        return steps[i]["Call"]["call"]

    def target(i):
        return call(i)["func"]["Regular"]

    def callee(i):
        return table["fun_decls"][target(i)["kind"]["Fun"]]["Ok"]

    def witness(i):
        return target(i)["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]

    def binary(i):
        return steps[i]["Assign"][1]["BinaryOp"]

    # Chase both the library entry and the concrete implementation. The
    # signature of the latter uses a raw pointer only in the trait metadata.
    proof = witness(95)
    trait = table["trait_decls"][proof["trait_decl_ref"]["id"]]["Ok"]
    impl = table["trait_impls"][proof["kind"]["TraitImpl"]["id"]]["Ok"]
    terminal = impl["methods"][2]["skip_binder"]
    raw = table["fun_decls"][terminal["id"]]["Ok"]
    fallback = steps[31]["Assign"][1]["Use"][0]["Read"]
    leaf = steps[89]["Assign"][1]["Ref"]["place"]
    first_region = target(23)["generics"]["regions"][0]
    unwind = steps[95]["Call"]["on_unwind"]["statements"]

    yield from (
        ("guard-polarity", switch["data"]["branches"][0][0]["Untagged"]["kind"], "Bool", True),
        ("ascii-shift", top[17]["Assign"][1]["BinaryOp"], 0, {"Shr": "Panic"}),
        ("ascii-cleanup", top[7]["Call"]["on_unwind"]["statements"][0]["kind"], "StorageDead", 2),
        ("duplicate-block", branch, "id", switch["branches"][0]["id"]),
        ("receiver", steps[29]["Assign"][1]["Ref"], "place", leaf),
        ("field", steps[90]["Assign"][1]["Ref"]["place"]["kind"]["Projection"][1], "Field", [None, 1]),
        ("read-count", target(91)["generics"], "const_generics", target(10)["generics"]["const_generics"]),
        ("lookup-impl", witness(23)["kind"]["TraitImpl"], "id", witness(36)["kind"]["TraitImpl"]["id"]),
        ("array-index", witness(36)["kind"]["TraitImpl"]["generics"], "trait_refs", []),
        ("eager-index", call(36)["args"][1]["Copy"][0]["kind"], "Local", 22),
        ("unwrap-drop", witness(39)["kind"]["BuiltinOrAuto"], "builtin_data", "TraitDestruct"),
        ("offset-width", binary(58), 2, {"Read": fallback}),
        ("offset-op", binary(77), 0, {"Sub": "Panic"}),
        ("offset-copy", steps[94]["Assign"][1]["Use"][0]["Copy"], 1, {}),
        ("offset-mention", steps[81]["Borrowck"]["FakeRead"]["kind"], "Local", 21),
        ("unchecked-input", call(95)["args"][1]["Move"]["kind"], "Local", 21),
        ("unchecked-safety", callee(95)["signature"], "is_unsafe", False),
        ("unchecked-call", call(95), "safety", "Unsafe"),
        ("unchecked-region", target(95)["generics"]["regions"], 0, first_region),
        ("slice-trait", trait["methods"][2]["skip_binder"]["signature"], "is_unsafe", False),
        ("slice-dispatch", terminal, "id", impl["methods"][0]["skip_binder"]["id"]),
        ("slice-impl", raw["src"]["TraitImpl"], "item_id", 0),
        ("slice-pointer", raw["signature"]["output"]["Untagged"]["RawPtr"], 1, "Mut"),
        ("cleanup", unwind[0]["kind"], "StorageDead", 22),
        ("shift", binary(105)[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"], 1, "7"),
        ("retirement", steps[116], "StorageDead", 22),
    )
    yield from table_edits(doc, root)


def _root(document, root_name):
    root, = (d for d in llbc_decls(document["translated"]["fun_decls"])
             if d and d["item_meta"]["is_local"] and d["src"] == "Normal"
             and llbc_path(d["item_meta"]["name"])[-1] == {"Ident": [root_name, 0]})
    return root


def mutations(document, root_name):
    yield from _changes(_edits(document, _root(document, root_name)))


def verify_changed_trie(run, emitter, folder, source):
    """A valid alternate table distinguishes a real lookup from a canned XID result."""
    doc = json.loads(source.read_bytes())
    trie, leaf, width, base, fallback = slots(doc, _root(doc, "is_xid_start"))
    for item, value in ((width, 3), (base, 7), (fallback, 2)):
        digits(doc, item)[1] = str(value)
    rows, data = payload(doc, trie), payload(doc, leaf)
    for array, index, value in ((rows, 5, 3), (rows, 2, 5), (data, 12, 0xA5), (data, 14, 0x5A)):
        unsigned(array[index]["Const"])[1] = str(value)

    # Check a hit at row 5 and a miss at the last scalar byte. An odd
    # width forces multiplication before division even for the small case.
    w, start, default = (int(digits(doc, v)[1]) for v in (width, base, fallback))
    cases = []
    for first in (0x80, 0x10FFF8):
        row, column = divmod(first // 8, w)
        k = int(unsigned(rows[row if row < len(rows) else default]["Const"])[1])
        offset = start + k * w // 2 + column
        cases.append([first, int(unsigned(data[offset]["Const"])[1])])

    changed, module = folder / "bad.llbc", folder / "altered.mjs"
    changed.write_text(json.dumps(doc, separators=(",", ":")))
    run([emitter, changed, module, folder / "only-is_xid_start.json"])
    run(["node", "--input-type=module", "-e", """
        import assert from "node:assert/strict";
        import { pathToFileURL } from "node:url";
        const { is_xid_start } = await import(pathToFileURL(process.argv[1]));
        for (const [first, byte] of JSON.parse(process.argv[2])) {
            for (let bit = 0; bit < 8; bit++) {
                const point = first + bit;
                assert.equal(is_xid_start(String.fromCodePoint(point)),
                    Boolean(byte & (1 << bit)), "changed trie at U+" + point.toString(16));
            }
        }
    """, module, json.dumps(cases)])
