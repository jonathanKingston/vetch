"""A source write between an unnamed comparison and switch forbids inlining."""
import copy
import json
from pathlib import Path
import subprocess
import sys


def main():
    emitter, llbc, bindings, temp = map(Path, sys.argv[1:])
    source = json.loads(llbc.read_text())
    found = False

    def mutate(node):
        nonlocal found
        if isinstance(node, dict):
            statements = node.get("statements", [])
            for index, statement in enumerate(statements):
                kind = statement.get("kind", {})
                assignment = kind.get("Assign") if isinstance(kind, dict) else None
                if not assignment:
                    continue
                dest, value = assignment
                binary = value.get("BinaryOp")
                if (binary and binary[0] == "Eq"
                        and binary[2].get("Const", {}).get("Untagged", {}).get("kind")
                        == {"Integer": {"Unsigned": ["U32", "1"]}}):
                    operand = binary[1]
                    place = operand.get("Move") or operand["Copy"][0]
                    write = copy.deepcopy(statement)
                    two = copy.deepcopy(binary[2])
                    two["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = "2"
                    write["kind"] = {"Assign": [copy.deepcopy(place), {"Use": [two, "Yes"]}]}
                    statements.insert(index + 1, write)
                    found = True
                    return
            for value in list(node.values()):
                if not found:
                    mutate(value)
        elif isinstance(node, list):
            for value in node:
                if not found:
                    mutate(value)

    mutate(source)
    assert found, "scanner equality fixture changed"
    mutated = temp / "comparison-write.llbc"
    mutated.write_text(json.dumps(source))
    output = temp / "comparison-write.mjs"
    subprocess.run([emitter, mutated, output, bindings], check=True)
    subprocess.run(["node", "--input-type=module", "-e", """
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
const {scan} = await import(pathToFileURL(process.argv[1]));
assert.deepEqual(scan(Uint8Array.of(32), 1, 0), {phase: 2, headings: 1});
assert.deepEqual(scan(Uint8Array.of(32), 0, 0), {phase: 2, headings: 0});
""", output], check=True)
    print("Readable emission kept the comparison before an intervening source write.")

    # Insert a single-use local in the guard prefix whose read belongs to the
    # loop body. It must not disappear into a condition that never uses it.
    source = json.loads(llbc.read_text())
    body = next(
        decl["body"]["Structured"]
        for slot in source["translated"]["fun_decls"]
        if (decl := slot.get("Ok")) and decl["item_meta"]["is_local"]
    )
    locals_ = body["locals"]["locals"]
    headings = next(local for local in locals_ if local["name"] == "headings")
    temp_id = max(local["index"] for local in locals_) + 1
    locals_.append({**headings, "index": temp_id, "name": None})
    loop = next(
        statement["kind"]["Loop"]["statements"]
        for statement in body["body"]["statements"]
        if isinstance(statement["kind"], dict) and "Loop" in statement["kind"]
    )
    guard = next(
        index for index, statement in enumerate(loop)
        if isinstance(statement["kind"], dict) and "Switch" in statement["kind"]
    )
    temp_place = {"kind": {"Local": temp_id}, "ty": headings["ty"]}
    heading_place = {"kind": {"Local": headings["index"]}, "ty": headings["ty"]}
    nine = {"Const": {"Untagged": {"kind": {"Integer": {"Unsigned": ["U32", "9"]}},
                                   "ty": headings["ty"]}}}
    loop.insert(guard + 1, {"kind": {"Assign": [heading_place, {"Use": [{"Move": temp_place}, "Yes"]}]}})
    loop.insert(0, {"kind": {"Assign": [temp_place, {"Use": [nine, "Yes"]}]}})
    mutated = temp / "guard-body-use.llbc"
    mutated.write_text(json.dumps(source))
    output = temp / "guard-body-use.mjs"
    subprocess.run([emitter, mutated, output, bindings], check=True)
    subprocess.run(["node", "--input-type=module", "-e", """
import assert from 'node:assert/strict';
import {pathToFileURL} from 'node:url';
const {scan} = await import(pathToFileURL(process.argv[1]));
assert.deepEqual(scan(Uint8Array.of(65), 0, 0), {phase: 2, headings: 9});
""", output], check=True)
    print("Readable emission kept a guard-prefix temporary that is used by the loop body.")


if __name__ == "__main__":
    main()
