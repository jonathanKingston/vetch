import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, plain, compact] = process.argv.slice(2);
const lines = execFileSync(native, { encoding: "utf8" }).trim().split("\n");
assert.equal(lines.length, 640);
assert.equal(lines.filter(line => line.endsWith(" panic")).length, 224);
const aliases = await import(pathToFileURL(compact));
const renamed = { min_u32: aliases.Math, max_u32: aliases.max, clamp_u32: aliases.Error };
for (const js of [await import(pathToFileURL(plain)), renamed]) {
  for (const line of lines) {
    const [name, ...fields] = line.split(" ");
    const expected = fields.pop();
    const args = fields.map(Number);
    if (expected === "panic") {
      assert.throws(() => js[name](...args), /^Error: Rust panic$/, line);
    } else {
      assert.equal(js[name](...args), Number(expected), line);
    }
  }
  assert.throws(() => js.min_u32(-1, 1), RangeError);
  assert.throws(() => js.max_u32(1, 0x100000000), RangeError);
  assert.throws(() => js.clamp_u32(1, 2.5, 3), RangeError);
}
console.log("Rust and both JavaScript modules agree on 640 u32 Ord cases, including 224 panics.");
