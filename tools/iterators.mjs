import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted, wasmEmitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 0xffffffff;
const IMAX = 0x7fffffff;
const IMIN = -0x80000000;
const cases = [];
for (const n of [0, 1, 2, 10, 1000, 92681, 92682, 92683, 92682 * 2]) cases.push(["usize_sum", n]);
for (const [a, b] of [[0, 0], [5, 9], [1000, 3], [1431655765, 0], [1431655765, 1],
                      [1431655766, 0], [MAX, 1], [MAX, MAX], [3, 2]]) {
  cases.push(["usize_mixed", a, b]);
}
const pairs = [[0, 0], [0, 1], [0, 10], [5, 3], [3, 3], [7, 100], [MAX - 3, MAX], [MAX, MAX], [MAX - 1, MAX]];
for (const [a, b] of pairs) {
  cases.push(["reversed", a, b]);
  for (const step of [0, 1, 2, 3, 7, 100, MAX]) cases.push(["stepped", a, b, step]);
}
for (const [a, b] of [[0, 0], [-5, 5], [3, -3], [-10, -1], [IMAX - 3, IMAX], [IMIN, IMIN + 3], [IMAX, IMAX], [IMIN, IMIN]]) {
  cases.push(["reversed_inclusive", a, b]);
}
for (const [a, b, c] of [[0, 0, 0], [1, 2, 3], [MAX, 0, 0], [MAX - 7, 0, 0], [2147483644, 0, 0], [1, 1, 1]]) {
  cases.push(["array_sum", a, b, c], ["weighted", a, b, c]);
  for (const wanted of [0, 1, 3, MAX]) cases.push(["first_index_of", a, b, c, wanted]);
}
for (const n of [0, 1, 2, 5, 100, 1000]) cases.push(["countdown_positions", n]);
for (const v of [0, 1, 2, 3, 100, 200, 201, 202, 203, MAX, MAX - 1]) {
  cases.push(["classify", v], ["halves", v], ["parity_code", v]);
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

assert.throws(() => js.stepped(1, 3, -1), RangeError);
assert.throws(() => js.countdown_positions(MAX + 1), RangeError);

// The native oracle uses host usize. Only the wasm32 unit should trap at
// these intermediate 32-bit boundaries, before the final cast to u32.
const wasm = await import(pathToFileURL(wasmEmitted));
assert.equal(wasm.usize_sum(92682), 4294930221);
assert.equal(wasm.usize_mixed(1431655765, 0), 765);
for (const n of [92683, 92682 * 2]) {
  assert.throws(() => wasm.usize_sum(n), /^Error: Rust panic$/);
}
for (const [a, b] of [[1431655765, 1], [1431655766, 0], [MAX, 1], [MAX, MAX]]) {
  assert.throws(() => wasm.usize_mixed(a, b), /^Error: Rust panic$/);
}

console.log(`Rust and JavaScript agree on ${cases.length} iterator and Option cases.`);
