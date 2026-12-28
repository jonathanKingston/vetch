import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [native, host, wasm] = process.argv.slice(2);
const option = "null | { value: string }";
const returns = {
  count_native: "usize", count_small: "number", code_points: "Array<number>",
  sum: "number", digest: "number", line_breaks: "number", hand_signs: "number", balance: "number",
  first: option, last: option, has_first: "boolean", missing_last: "boolean",
  first_or_question: "string", require_first: "string", last_code: "number",
  classify_first: "number", ends_with_marker: "boolean", starts_with_digit: "boolean",
  first_is_astral: "boolean", last_or_blank: "string", last_or_missing_is_x: "boolean",
};
const functions = Object.keys(returns).sort();
function nativeResult(name, raw) {
  const value = JSON.parse(raw);
  if (returns[name] === option) return value === null ? null : { value: String.fromCodePoint(value) };
  return returns[name] === "string" ? String.fromCodePoint(value) : value;
}
const largest = "\u{10ffff}";
const lastSafe = Math.floor(0xffffffff / 0x10ffff);
const texts = [
  "", "a", "e\u0301", "é", "🇫🇷", "👩🏻‍💻", "a\0\n\tb\r", "\r\n\u2028\u2029",
  "\ud7ff\ue000\uffff\u{10000}", largest, "✓✗", "++-", "✗✓", "-+",
  "b", "0", "9", "/", ":", "９", "a?", "x!", "0x", "💡", "a💡", "💡a", "\0", "a\0",
  "\\", '"', "\u{10000}z", "z\u{10000}", "\uffff", "\ud7ff", "\ue000",
  "👊👐", "\u{1f449}\u{1f451}", largest.repeat(lastSafe), largest.repeat(lastSafe + 1),
];
// Include mixed scalar values, ordered range endpoints and repeated arms.
const alphabet = Array.from("+-✓✗👊👍👐\u{1f449}\u{1f451}a \0\r\n\u2028\u2029Ω𐐀");
let seed = 97;
for (let length = 1; length <= 48; length++) {
  let text = "";
  for (let i = 0; i < length; i++) {
    seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0;
    text += alphabet[seed % alphabet.length];
  }
  texts.push(text);
}
const cases = texts.flatMap(text => functions.map(name => [name, text]));
// Traverse a long suffix without overflowing the JavaScript call stack.
cases.push(["last", "a".repeat(65536) + "💡"], ["last_code", "💡".repeat(65536) + "\0"]);
const input = cases.map(([name, text]) =>
  "chars/" + name + "\t" + Array.from(text, ch => ch.codePointAt(0)).join(",")).join("\n");
const expected = execFileSync(native, { encoding: "utf8", input: input + "\n" }).trimEnd().split("\n");
assert.equal(expected.length, cases.length);
for (const file of [host, wasm]) {
  const js = await import(pathToFileURL(file));
  assert.deepEqual(Object.keys(js).sort(), functions);
  const declarations = readFileSync(file.replace(/\.mjs$/, ".d.mts"), "utf8");
  const usize = file === host ? "number | bigint" : "number";
  const signatures = Object.entries(returns).map(([name, result]) =>
    `export function ${name}(p0: string): ${result === "usize" ? usize : result};`);
  assert.deepEqual(declarations.trimEnd().split("\n").sort(), signatures.sort());
  const panics = new Set();
  for (const [index, [name, text]] of cases.entries()) {
    const label = name + " case " + index;
    if (expected[index] === "panic") {
      assert.throws(() => js[name](text), /^Error: Rust panic$/, label);
      panics.add(name);
    } else {
      assert.deepEqual(js[name](text), nativeResult(name, expected[index]), label);
    }
  }
  assert.deepEqual([...panics].sort(), ["balance", "digest", "require_first", "sum"]);
  for (const name of functions) {
    for (const bad of [null, 5, new String("a"), "\ud800", "a\udfff", "\ud800\ud800"]) {
      assert.throws(() => js[name](bad), TypeError, name);
    }
  }
}
console.log(`Native Rust agrees with host and wasm32 char loops on ${cases.length * 2} cases.`);
