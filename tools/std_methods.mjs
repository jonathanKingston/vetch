import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 0xffffffff;
const IMAX = 0x7fffffff;
const IMIN = -0x80000000;
const us = [0, 1, 2, 3, 7, 8, 31, 32, 33, 1000, 65535, 65536, 0x80000000, IMAX, MAX - 1, MAX];
const is = [0, 1, -1, 2, -2, 7, -7, 1000, -1000, 46340, -46341, IMAX, IMAX - 1, IMIN, IMIN + 1];
const cases = [];
for (const a of us) {
  cases.push(["clone_then_mutate", a], ["default_point", a], ["bit_counts", a], ["power_of_two", a]);
  for (const b of [0, 1, 5, -5, IMAX, IMIN]) cases.push(["copy_is_independent", a, b]);
  for (const b of us) {
    cases.push(["min_u32", a, b], ["abs_diff_u32", a, b], ["saturating_u32", a, b], ["points_differ", a, b]);
    if (b < 40 || b === MAX) cases.push(["rotate", a, b]);
    for (const dot of [true, false]) cases.push(["tagged_equal", a, b, dot]);
  }
  for (const [low, high] of [[0, 10], [5, 5], [10, 5], [0, MAX], [1000, 65536]]) {
    cases.push(["clamp_u32", a, low, high]);
  }
}
for (const base of [0, 1, 2, 3, 10, 65535, 65536, MAX]) {
  for (const exp of [0, 1, 2, 3, 16, 31, 32, 33, MAX]) cases.push(["pow_u32", base, exp]);
}
for (const base of [0, 1, -1, 2, -2, 3, -3, 46340, -46341, IMIN]) {
  for (const exp of [0, 1, 2, 3, 30, 31, 32, MAX]) cases.push(["pow_i32", base, exp]);
}
for (const a of is) {
  cases.push(["abs_i32", a], ["unsigned_abs_i32", a], ["signum_i32", a], ["signed_bit_counts", a]);
  for (const b of is) {
    cases.push(["max_i32", a, b], ["abs_diff_i32", a, b], ["saturating_i32", a, b]);
  }
}
for (const [a, b, c, d] of [[1, 2, 1, 2], [1, 2, 1, 3], [0, -1, 1, -1], [MAX, IMIN, MAX, IMIN]]) {
  cases.push(["points_equal", a, b, c, d]);
}

const lines = cases.map(case_ => case_.join(" "));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    continue;
  }
  const got = js[name](...args);
  assert.ok(Object.is(got, JSON.parse(expected[index])),
    `${lines[index]}: expected ${expected[index]}, got ${got}`);
}
console.log(`Rust and JavaScript agree on ${cases.length} derive and std-method cases.`);
