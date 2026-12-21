// The native fixture calls the same Rust definitions selected by the CLI.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [, , native, module, transformed, fieldMix, loopMix, aliases] = process.argv;
const api = await import(pathToFileURL(module));
const max = 0xffff_ffff;
const rows = execFileSync(native, { encoding: "utf8" }).trim().split("\n").map(JSON.parse);
const aliasesByName = { evens: "fill", doubled_slots: "fillSlots", pop_twice: "drain" };
const covered = new Set();
assert.equal(rows.length, 65);
for (const [name, args, expected] of rows) {
  const method = aliasesByName[name] ?? name;
  covered.add(method);
  const run = () => api[method](...args);
  if (expected === "panic") assert.throws(run, /^Error: Rust panic$/);
  else assert.deepEqual(run(), expected);
}
assert.deepEqual(Object.keys(api), [...covered].sort());
for (const append of [api.fill, api.fillSlots]) {
  const first = append(3);
  first[0] = max;
  assert.deepEqual(append(3), [0, 2, 4]);
}
for (const invalid of [-1, 1.25, 2 ** 32, false]) {
  assert.throws(() => api.fill(invalid), RangeError);
  assert.throws(() => api.fillSlots(invalid), RangeError);
  assert.throws(() => api.drain(0, invalid), RangeError);
}

// The second document changes literal operands and one operation. The direct append
// must now trap on its third multiplication, before inserting the value.
if (transformed) {
  const updated = await import(pathToFileURL(transformed));
  assert.deepEqual(updated.fill(2), [0, max]);
  assert.throws(() => updated.fill(3), /^Error: Rust panic$/);
  assert.deepEqual(updated.fillSlots(4), [0, 3, 6, 9]);
  assert.deepEqual(updated.squares(4), [0, 0, 0, 0]);
  assert.equal(updated.drain(1, 2), 201);
  assert.throws(() => updated.drain(0, 42949673), /^Error: Rust panic$/);
}
if (fieldMix) {
  const { Number: plain, Object: rebound } = await import(pathToFileURL(fieldMix));
  assert.equal(plain(1, 2), 3);
  assert.equal(rebound(1, 2), 703);
  assert.throws(() => plain(max, 1), /^Error: Rust panic$/);
  assert.throws(() => rebound(1, max), /^Error: Rust panic$/);
  assert.throws(() => plain("1", 2), RangeError);
  const { Number: add, Object: drain } = await import(pathToFileURL(loopMix));
  assert.equal(add(1, 2), 3);
  assert.equal(drain(1, 2), 21);
  assert.throws(() => drain(0, max), /^Error: Rust panic$/);
  const keywords = await import(pathToFileURL(aliases));
  assert.deepEqual(Object.keys(keywords), ["__proto__", "class", "default", "switch"]);
  assert.equal(Object.getPrototypeOf(keywords), null);
  assert.equal(keywords.default(1, 2), 3);
  assert.equal(keywords.class(1, 2), 703);
  assert.equal(keywords.switch(1, 2), 21);
  assert.deepEqual(keywords.__proto__(3), [0, 2, 4]);
}
console.log(`Fresh vector loops passed ${rows.length} native comparisons and alias checks.`);
