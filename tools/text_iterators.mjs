import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
// ASCII, multi-byte UTF-8, astral characters and separators at the edges.
const texts = ["", "a", "a,b", ",a,,b,", "héllo wörld", "日本 語", "😀x😀", " lead", "trail ", "  two  spaces ", "a😀b😀c", "𝄞,a😀"];
const separators = ["", ",", " ", "😀", "ab", "日本", ",,"];
const cases = [];
for (const t of texts) {
  cases.push(["words", t], ["byte_sum", t], ["high_bytes", t], ["owned_len", t]);
  for (const s of separators) cases.push(["piece_count", t, s], ["longest_piece", t, s]);
}

const lines = cases.map(([name, ...args]) => [name, ...args].join("\t"));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
}).trim().split("\n");
assert.equal(expected.length, cases.length);

for (const [index, [name, ...args]] of cases.entries()) {
  assert.notEqual(expected[index], "panic", lines[index]);
  assert.deepEqual(js[name](...args), JSON.parse(expected[index]), `${lines[index]}: expected ${expected[index]}`);
}
console.log(`Rust and JavaScript agree on ${cases.length} split, bytes and String::len cases.`);
