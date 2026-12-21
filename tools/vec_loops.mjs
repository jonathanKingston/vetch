import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 0xffffffff;
const texts = ["", "a", "apricot", "pe", "héllo", "😀x", "日本"];
const cases = [];
for (const t of texts) {
  for (const q of [0, 1, 7, MAX - 3, MAX - 2]) {
    cases.push(["total_qty", t, q]);
    for (const p of ["", "a", "p", "😀", "日"]) cases.push(["in_stock", p, t, q]);
  }
  for (const u of texts) cases.push(["name_bytes", t, u]);
}
for (const rows of [0, 1, 2, 5, 100]) {
  for (const scale of [0, 1, 3, 1000, 0x7fffffff, MAX]) cases.push(["grid_sum", rows, scale]);
}

const lines = cases.map(([name, ...args]) => [name, ...args].join("\t"));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

let panics = 0;
for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    panics++;
    continue;
  }
  assert.deepEqual(js[name](...args), JSON.parse(expected[index]), `${lines[index]}: expected ${expected[index]}`);
}
console.log(`Rust and JavaScript agree on ${cases.length} vector loop cases (${panics} panics).`);
