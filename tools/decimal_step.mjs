import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const { decimal_step: step } = await import(pathToFileURL(emitted));
const values = new Set([0, 1, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff]);
const powers = Array.from({ length: 9 }, (_, i) => 10 ** (i + 1));
for (const base of [2560, 655360, 167772160, ...powers]) {
  for (let delta = -10; delta <= 10; delta++) values.add(base + delta);
}
const rows = execFileSync(native, { input: [...values].join("\n") + "\n", encoding: "utf8" }).trim().split("\n");
assert.equal(rows.length, values.size);
let index = 0;
for (const n of values) {
  const [rest, ascii] = rows[index++].split(" ").map(Number);
  assert.deepEqual(step(n), { rest, ascii });
  let value = n, text = "";
  do {
    const d = step(value);
    text = String.fromCharCode(d.ascii) + text;
    value = d.rest;
    assert.ok(text.length <= 10);
  } while (value);
  assert.equal(text, String(n));
}
for (const bad of [-1, 2 ** 32, 0.5, "1", NaN]) assert.throws(() => step(bad), RangeError);
console.log(`Rust and JS agree on ${values.size} decimal steps and their repeated digits.`);
