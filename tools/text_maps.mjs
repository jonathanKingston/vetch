import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [nativeFile, jsFile, mode] = process.argv.slice(2);
const moduleUrl = pathToFileURL(jsFile).href;
const api = await import(moduleUrl);
const { definitions, definition_slot, replace } = api;
const foreign = await import(moduleUrl + "?other-module");
const maps = [definitions(), definitions()];
const operations = [
  [0, "", false],
  [0, "__proto__", true],
  [0, "__proto__", false],
  [1, "__proto__", true],
  [0, "constructor", false],
  [0, "constructor", true],
  [0, "toString", true],
  [0, "🙂", true],
  [0, "é", true],
  [0, "e\u0301", true],
  [0, "é", true],
  [1, "", false],
  [1, "🙂", true],
  [1, "", true],
];
const observations = operations.map(([slot, name, commit]) => definition_slot(maps[slot], name, commit));
assert.deepEqual(observations.slice(0, 7), [1, 1, 0, 1, 2, 2, 3]);
assert.notEqual(maps[0], maps[1]);
const missing = replace(maps[0], "missing", 0);
const zero = replace(maps[0], "missing", 0xffffffff);
const max = replace(maps[0], "missing", 1);
assert.equal(missing, null);
assert.deepEqual(zero, { value: 0 });
assert.deepEqual(max, { value: 0xffffffff });
observations.push(missing, zero.value, max.value);
observations.push(definition_slot(maps[0], "unseen", false));
observations.push(definition_slot(maps[1], "missing", false));
const native = execFileSync(nativeFile, { encoding: "utf8" }).trimEnd().split("\n");
assert.deepEqual(observations.map(String), native);
if (mode === "--mixed") {
  assert.equal(api.negate(true), false);
  assert.equal(api.default("missing", maps[0]), true);
  assert.equal(api.default("missing", maps[1]), false);
  assert.equal(api.count(maps[0]), 7);
  assert.equal(api.count(maps[1]), 3);
  // Both inserts must run in order even though the first result is unused.
  assert.deepEqual(api.twice(maps[1], "x", 0, 7), {value: 0});
  assert.deepEqual(replace(maps[1], "x", 9), {value: 7});
  assert.equal(api.count(maps[1]), 4);
}
for (const invalid of [{}, new Map(), Object.create(maps[0]), new Proxy(maps[0], {}), foreign.definitions(), null, 0]) {
  assert.throws(() => definition_slot(invalid, "x", true), TypeError);
  assert.throws(() => replace(invalid, "x", 1), TypeError);
}
// A refused label/insert value can't add a key.
const empty = definitions();
assert.throws(() => definition_slot(empty, "\ud800", true), TypeError);
assert.throws(() => definition_slot(empty, "x", 1), TypeError);
assert.throws(() => replace(empty, "\udfff", 1), TypeError);
for (const invalid of [-1, 1.5, 0x100000000, NaN, Infinity, 1n, "1"]) {
  assert.throws(() => replace(empty, "x", invalid), RangeError);
}
assert.equal(definition_slot(empty, "x", true), 1);
console.log(`Rust and emitted JS agree on ${observations.length} map observations and reject invalid boundary values`);
