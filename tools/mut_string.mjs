import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const { append, decorate } = await import(pathToFileURL(emitted));
const args = [], actual = [];
for (const initial of ["", "prefix", "e\u0301", "🚀", "日本語"]) {
  for (const suffix of ["", "abc", "é", "𝄞\n"]) {
    for (const reset of [false, true]) {
      args.push(initial, suffix, String(reset));
      const cell = { value: initial };
      assert.equal(append(cell, suffix, reset), undefined);
      actual.push(cell.value);
      append(cell, suffix, false);
      actual.push(cell.value, decorate(initial, suffix, reset));
    }
  }
}
// Arguments cannot contain NUL, so it separates observations even with newlines.
const expected = execFileSync(native, args, { encoding: "utf8" }).split("\0");
assert.equal(expected.pop(), "");
assert.deepEqual(actual, expected);
for (const bad of ["", null, {}, { value: 1 }, { value: "\ud800" }, Object.freeze({ value: "x" })]) {
  assert.throws(() => append(bad, "x", false), TypeError);
}
console.log(`Mutable String: ${actual.length} native observations matched.`);
