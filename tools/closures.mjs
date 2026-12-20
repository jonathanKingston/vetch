import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 0xffffffff;
const IMAX = 0x7fffffff;
const IMIN = -0x80000000;
const unsigned = [0, 1, 2, 3, 4, 7, 8, 30, 31, 65535, 65536, 131072, 2147483646, MAX - 1, MAX];
const signed = [IMIN, IMIN + 1, -9, -1, 0, 1, 2, 3, 4, 5, 9, IMAX - 1, IMAX];
const cases = [];
for (const x of unsigned) {
  cases.push(["direct", x], ["chained", x], ["flag", x]);
  for (const k of [0, 1, 2, 3, 10, 65535, MAX]) {
    cases.push(["captured", x, k], ["generic", x, k], ["mapped", x, k], ["bumped", x, k],
      ["chained_closure", x, k], ["filtered", x, k]);
  }
}
for (const n of [0, 1, 2, 10, 100, 1000]) {
  for (const k of [0, 1, 2, 3, 7, MAX]) {
    cases.push(["tally", n, k], ["tally_fields", n, k], ["running", n, k]);
  }
}
for (const a of signed) {
  for (const b of signed) cases.push(["once", a, b], ["tests", a, b], ["fallback", a, b]);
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

console.log(`Rust and JavaScript agree on ${cases.length} closure and Option combinator cases.`);
