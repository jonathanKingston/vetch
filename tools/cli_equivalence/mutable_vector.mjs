// Check native return values, panic paths and writes that survive a panic.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [, , emitted, native] = process.argv;
const library = await import(pathToFileURL(emitted));
const rows = readFileSync(native, "utf8").trim().split("\n").map(JSON.parse);
const covered = new Set();
let panics = 0;
for (const [name, input, args, result, after] of rows) {
  const receiver = Array.isArray(input) ? [...input] : input;
  const run = () => library[name](receiver, ...args);
  const label = JSON.stringify([name, input, args]);
  if (result === "panic") {
    assert.throws(run, /^Error: Rust panic$/, label);
    panics++;
  } else if (Array.isArray(result)) {
    const output = run();
    assert.deepEqual(output, result, label);
    output.push(-1);
    assert.deepEqual(run(), result, label);
  } else {
    assert.equal(run(), result === null ? undefined : result, label);
  }
  assert.deepEqual(receiver, after, label);
  covered.add(name);
}
assert.deepEqual([...covered].sort(), Object.keys(library).sort());

// Observe reads as well as writes. Factor out the common input validation
// prefix using a failing RHS, which Rust evaluates before the first borrow.
const max = 0xffff_ffff;
function trace(name, args, panic = false) {
  const events = [];
  const v = new Proxy([3, 5], {
    get(target, key) {
      events.push(key);
      return target[key];
    },
    set(target, key, value) {
      events.push([key, value]);
      target[key] = value;
      return true;
    },
  });
  const run = () => library[name](v, ...args);
  if (panic) assert.throws(run, /^Error: Rust panic$/);
  else run();
  return events;
}
const guard = trace("rhs_first", [0, max], true);
assert.deepEqual(trace("word_count", []), [...guard, "length"]);
assert.deepEqual(trace("sum_words", []), [...guard, "length", "0", "1"]);
assert.deepEqual(trace("unused", [2], true), [...guard, "length"]);
assert.deepEqual(trace("put", [1, 9]), [...guard, "length", ["1", 9]]);
assert.deepEqual(trace("previous", [0, 4]), [...guard, "length", "0", "0", ["0", 7]]);
assert.deepEqual(trace("later", [0, 2], true), [...guard, "length", ["0", 7], "length"]);
assert.deepEqual(trace("copy_to_first", [1]), [...guard, "length", "1", "length", ["0", 5]]);
assert.deepEqual(trace("reborrow", [1, 2]), [...guard, "length", "1", ["1", 7], "1"]);

// The original sequential scenario includes a failed update on a slot
// changed by the preceding call, then a borrow with an unused result.
const items = [7, 254];
assert.equal(library.bump(items, 1, false), 0);
assert.equal(library.bump(items, 1, true), 255);
assert.throws(() => library.bump(items, 1, true), /^Error: Rust panic$/);
for (const write of [false, true])
  assert.throws(() => library.bump(items, 2, write), /^Error: Rust panic$/);
assert.deepEqual(items, [7, 255]);

// JSON cannot distinguish signed zero or carry non-finite floats. Check
// copies through the live slot directly against the shared Number ABI.
const zeros = [1];
library.put(zeros, -0, -0);
assert(Object.is(zeros[0], -0));
for (const value of [-0, NaN, Infinity, -Infinity]) {
  const floats = [value];
  assert(Object.is(library.real(floats, 0, 2), value));
  assert.equal(library.real(floats, 0, value), 2);
  assert(Object.is(floats[0], value));
}

for (const [name, values, args] of [
  ["bump", [256], [0, true]],
  ["bump", [0], [0, 1]],
  ["sum_words", [0, -1], []],
  ["word_count", [max + 1], []],
  ["signed_count", [-0], []],
  ["signed_at", [0x8000_0000], [0]],
  ["signed_at", [0], [-1]],
  ["put", [0], [-1, 5]],
  ["put", [0], [0, max + 1]],
  ["put", [0], [0.5, 0]],
  ["put", [0, -1], [0, 1]],
  ["later", [0], [0, -1]],
  ["signed", [0], [0, 0x8000_0000]],
  ["signed", [0], [0, -0]],
  ["flag", [true], [0, 0]],
  ["real", [0], [0, "1"]],
]) {
  const vector = [...values];
  assert.throws(() => library[name](vector, ...args), /^(Type|Range)Error:/);
  assert.deepEqual(vector, values);
}
// Cross the host recursion limit and recheck the element after validation.
assert.equal(library.sum_words(new Array(30000).fill(1)), 30000);
let reads = 0;
const unstable = [0];
Object.defineProperty(unstable, 0, { get: () => ++reads === 1 ? 4 : -1 });
assert.throws(() => library.sum_words(unstable), TypeError);
assert.equal(reads, 2);
// The helper must recheck its own read after the caller copies the slot.
let fetched = 0, writes = 0;
const changed = Object.defineProperty([0], 0, {
  get: () => ++fetched <= 2 ? 4 : -1,
  set() { writes++; },
});
assert.throws(() => library.previous(changed, 0, 1), TypeError);
assert.deepEqual([fetched, writes], [3, 0]);

console.log(`Shared vector and slice operations passed ${rows.length} comparisons (${panics} panics), operation order and ABI checks.`);
