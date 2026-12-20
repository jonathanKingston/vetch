import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 0xffffffff;
// Bounds keep every loop short: near zero and near the type's limits.
const pairs = [[0, 0], [0, 1], [0, 10], [5, 3], [3, 3], [7, 100], [0, 92682], [0, 92683],
  [MAX - 3, MAX], [MAX, MAX], [MAX - 1, MAX], [MAX, 0]];
const signed = [[0, 0], [-5, 5], [3, -3], [-10, -1], [2147483640, 2147483647],
  [-2147483648, -2147483645], [2147483646, 2147483647], [0, 65535], [0, 65536]];
const cases = [];
for (const [a, b] of pairs) {
  cases.push(["sum", a, b], ["count_inclusive", a, b]);
  for (const divisor of [0, 1, 7, 1000]) cases.push(["first_multiple", a, b, divisor]);
}
for (const [a, b] of signed) cases.push(["signed_sum", a, b], ["countdown", b, a]);
for (const width of [0, 1, 3, 40]) for (const height of [0, 1, 5, 40]) cases.push(["grid", width, height]);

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
console.log(`Rust and JavaScript agree on ${cases.length} range loop cases.`);
