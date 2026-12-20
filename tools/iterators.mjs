import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 0xffffffff;
const IMAX = 0x7fffffff;
const IMIN = -0x80000000;
const cases = [];
for (const n of [0, 1, 2, 10, 1000, 92681, 92682]) cases.push(["usize_sum", n]);
for (const [a, b] of [[0, 0], [5, 9], [1000, 3], [1431655765, 0], [3, 2]]) {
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

// `usize` is 32-bit, as on wasm32: these panic in the emitted JS. A 64-bit
// native build would not, so they are not compared with it.
assert.throws(() => js.usize_sum(92682 * 2), /^Error: Rust panic$/);
assert.throws(() => js.usize_mixed(1431655766, 0), /^Error: Rust panic$/);
// Seed the private emitted helper directly. Driving 2^32 Rust iterations
// would otherwise be necessary to reach this exact 32-bit count boundary.
const emittedSource = readFileSync(emitted, "utf8");
const enumerateSource = emittedSource.match(/^function \$enumerate_next\(iter, next\) \{\n[\s\S]*?^\}/m);
assert.ok(enumerateSource, "expected the emitted enumerate helper");
const helperURL = "data:text/javascript," + encodeURIComponent(
  enumerateSource[0] + "\nexport { $enumerate_next };",
);
const { $enumerate_next: enumerateNext } = await import(helperURL);
const iter = { count: MAX - 1, inner: { reads: 0 } };
const one = (inner) => ({ value: ++inner.reads });
assert.deepEqual(enumerateNext(iter, one), { value: [MAX - 1, 1] });
assert.equal(iter.count, MAX);
assert.throws(() => enumerateNext(iter, one), /^Error: Rust panic$/);
assert.equal(iter.inner.reads, 2, "overflow must happen after exactly one inner step");
assert.equal(iter.count, MAX, "the count must not wrap or advance after a trap");
assert.equal(enumerateNext(iter, (inner) => (inner.reads++, null)), null);
assert.equal(iter.inner.reads, 3, "exhaustion still steps the inner iterator once");
assert.equal(iter.count, MAX);

console.log(`Rust and JavaScript agree on ${cases.length} iterator and Option cases.`);
