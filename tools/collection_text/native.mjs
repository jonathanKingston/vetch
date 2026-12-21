// Compare each selected shared export with tools/collections_native.rs.
import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, module, ...names] = process.argv.slice(2);
const js = await import(pathToFileURL(module));
assert.deepEqual(Object.keys(js), [...names].sort());

const texts = ["", "a", "ab", "A", "é", "日本語", "🙂", "🦀𝄞x", "a\\b", '"', " ", "empty", "!", "é".repeat(512)];
// The native runner frames rows with tabs and line breaks. It prints strings
// using Rust debug syntax, so reserve NUL and combining marks for bool results.
const comparisons = [...texts, "e\u0301", "\0", "a\0b"];
const rows = [];
for (const name of names) {
  const pair = name === "same" || name === "different";
  if (pair) {
    for (const x of comparisons) {
      for (const y of comparisons) rows.push([name, x, y]);
    }
  } else {
    for (const x of texts) rows.push([name, x]);
    for (const x of ["\0a\n", "\t", "e\u0301", "\u{10ffff}"]) {
      assert.equal(js[name](x), name === "copies" ? x + x : x + "!");
    }
  }
  assert.throws(() => js[name](), TypeError);
  if (pair) assert.throws(() => js[name](""), TypeError);
  const hostile = { toString() { throw new Error("unexpected conversion"); } };
  for (const bad of [null, undefined, 1, true, [], new String("x"), hostile, "\ud800", "\udc00", "x\ud800x"]) {
    assert.throws(() => js[name](bad, "x"), TypeError);
    if (pair) assert.throws(() => js[name]("x", bad), TypeError);
  }
}
const input = rows.map(row => row.join("\t")).join("\n") + "\n";
const replies = execFileSync(native, {input, encoding: "utf8", maxBuffer: 1 << 24}).trimEnd().split("\n");
assert.equal(replies.length, rows.length);
for (const [i, [name, ...args]] of rows.entries()) {
  assert.equal(js[name](...args), JSON.parse(replies[i]), JSON.stringify(rows[i]));
}
console.log("Rust and shared JavaScript agree on " + rows.length + " collection text cases.");
