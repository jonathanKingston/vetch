"""Test the opt-in representation for Rust Option and the checked host ABI."""
import json
import subprocess

from test_validation import require_rejection


def verify_typed_host(emitter, llbc, temp):
    bindings = temp / "typed_host.json"
    data = {
        "owned_collections": True,
        "imports": {
            "query_value": ["./typed-host-platform.mjs", "query_value"],
            "mark": ["./typed-host-platform.mjs", "mark"],
        },
        "host_signatures": {"query_value": [["u32"], "?text"], "mark": [["u32"], "u32"]},
    }
    (temp / "typed-host-platform.mjs").write_text("""
export function query_value(index) {
  return index === 1 ? null : {value: "café"};
}
export const marks = [];
export let failAt = 0;
export function setFailure(tag) { failAt = tag; }
export function mark(tag) {
  marks.push(tag);
  if (tag === failAt) throw new Error("host failure");
  return tag;
}
""")
    source = """
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
const url = pathToFileURL(process.argv[1]);
const { absent, find, evaluation_order } = await import(url);
const { marks, setFailure } = await import(new URL("./typed-host-platform.mjs", url));
assert.equal(find(0), null);
assert.deepEqual(find(1), {value: null});
assert.deepEqual(find(2), {value: {value: "café"}});
assert.equal(absent(null), true);
assert.equal(absent({value: "x"}), false);
assert.throws(() => absent({value: false}), /Invalid Rust value/);
assert.throws(() => absent(Object.assign([], {value: "x"})), /Invalid Rust value/);
assert.deepEqual(evaluation_order(), [8, 9]);
assert.deepEqual(marks.splice(0), [7, 8, 9]);
setFailure(8);
assert.throws(evaluation_order, /host failure/);
assert.deepEqual(marks, [7, 8]);
"""
    for compact in (False, True):
        data.update(readable_locals=compact, compact_locals=compact)
        bindings.write_text(json.dumps(data))
        module = temp / f"typed-host-{compact}.mjs"
        subprocess.run([emitter, llbc, module, bindings], check=True)
        subprocess.run(["node", "--input-type=module", "-e", source, module], check=True)
    data["host_signatures"]["query_value"] = [["bool"], "?text"]
    bindings.write_text(json.dumps(data))
    wrong = temp / "wrong-host.mjs"
    result = subprocess.run([emitter, llbc, wrong, bindings], text=True, capture_output=True)
    require_rejection(result, "typed host mismatch", diagnostic="no reviewed host authority for these bindings")
    if wrong.exists() or wrong.with_suffix(".d.mts").exists():
        raise SystemExit("Published output for a mismatched host signature")
    print("Concrete Rust Option preserves nested absence. Host order and exceptions agreed in both emit modes. Emitter rejected a checked argument mismatch.")
