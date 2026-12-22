import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const lines = execFileSync(native, { encoding: "utf8" }).trim().split("\n");
assert.equal(lines.length, 56);
for (const line of lines) {
  const [name, ...fields] = line.split(" ");
  const expected = fields.pop();
  const args = fields.map(value => JSON.parse(value));
  if (expected === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, line);
  } else {
    assert.equal(js[name](...args), JSON.parse(expected), line);
  }
}
assert.throws(() => js.present(0, 1), TypeError);
assert.throws(() => js.absent(false, -1), RangeError);
assert.throws(() => js.copied(true, 2, 0), TypeError);
console.log("Rust and JavaScript agree on 56 scalar Option predicate and copy cases.");
