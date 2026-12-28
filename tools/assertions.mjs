import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted, debug, edition] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const cases = [];
const values = [0, 1, 2, 98, 99, 100, 0xfffffffe, 0xffffffff];
for (const value of values) {
  for (const limit of values) cases.push(["assert_below", value, limit]);
  for (const enabled of [true, false]) cases.push(["debug_enabled", value, enabled]);
  cases.push(["unreachable_code", value]);
}

const lines = cases.map(args => args.join(" "));
const expected = execFileSync(native, {
  input: lines.join("\n") + "\n",
  encoding: "utf8",
}).trim().split("\n");
assert.equal(expected.length, cases.length);
assert.equal(expected[lines.indexOf("debug_enabled 1 false")], debug === "on" ? "panic" : "1");
assert.equal(expected[lines.indexOf("debug_enabled 0 true")], debug === "on" ? "panic" : "0");
for (const [i, [name, ...args]] of cases.entries()) {
  if (expected[i] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[i]);
  } else {
    assert.equal(js[name](...args), Number(expected[i]), lines[i]);
  }
}
assert.throws(() => js.debug_enabled(3, 1), TypeError);
assert.throws(() => js.assert_below(-1, 0), RangeError);
console.log(`Rust ${edition} and JavaScript agree on ${cases.length} assertion cases with debug assertions ${debug}.`);
