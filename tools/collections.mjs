import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { pathToFileURL } from "node:url";

const [native, emitted] = process.argv.slice(2);
const js = await import(pathToFileURL(emitted));
const MAX = 0xffffffff;
// Text cases cover ASCII, multi-byte UTF-8 and astral characters.
const texts = ["", "a", "ab", "abc", "bab", "héllo", "日本語", "😀x😀", "a\\b", "quote\"d", " a b ", "𝄞 a😀"];
const lists = [[], [1], [1, 2, 3], [MAX, 1], [0, 0, 0, 0], [7, MAX]];
const cases = [];
for (const t of texts) {
  cases.push(["byte_length", t], ["copies", t], ["char_digest", t], ["without_spaces", t], ["low_bytes", t], ["shout", t]);
  for (const flag of [false, true]) cases.push(["greet", t, flag]);
  for (const u of ["", "a", "b", "😀", "日本"]) {
    cases.push(["same", t, u], ["different", t, u], ["mentions", t, u], ["opens_with", t, u]);
    for (const keep of [false, true]) cases.push(["two_lines", t, u, keep]);
  }
}
// No normalization, regular expression parsing or code-unit truncation.
for (const [left, right] of [["é", "e\u0301"], ["𝐀𝄞", "𝄞"], [".*$&", ".*"], ["a", "^a$"]]) {
  cases.push(["same", left, right], ["different", left, right], ["mentions", left, right]);
}
// Probe the BMP boundary, embedded NUL, combining marks and wrapping
// arithmetic. The native text protocol cannot encode every control byte.
for (const text of ["\0a\uffff\u{10000}a\u{10ffff}", "e\u0301 a🦀".repeat(32)]) {
  cases.push(["char_digest", text], ["low_bytes", text]);
  assert.equal(js.without_spaces(text), text.replaceAll(" ", ""));
}
for (const n of [0, 1, 5, 100]) cases.push(["evens", n]);
for (const l of lists) {
  cases.push(["total", l], ["weighted_slice", l]);
  for (const i of [0, 1, 3, MAX]) cases.push(["indexed", l, i]);
}
for (const [a, b] of [[0, 0], [1, 2], [9, 9], [MAX, 0], [429496729, 5], [429496729, 6]]) cases.push(["pop_twice", a, b]);

const encode = value => Array.isArray(value) ? value.join(",") : String(value);
const lines = cases.map(([name, ...args]) => [name, ...args.map(encode)].join("\t"));
const expected = execFileSync(native, {
  encoding: "utf8",
  input: lines.join("\n") + "\n",
  maxBuffer: 1 << 30,
}).trim().split("\n");
assert.equal(expected.length, cases.length);

let panics = 0;
for (const [index, [name, ...args]] of cases.entries()) {
  if (expected[index] === "panic") {
    assert.throws(() => js[name](...args), /^Error: Rust panic$/, lines[index]);
    panics++;
    continue;
  }
  const got = js[name](...args);
  assert.deepEqual(got, JSON.parse(expected[index]), `${lines[index]}: expected ${expected[index]}`);
}

// Exports check their JS arguments.
assert.throws(() => js.greet(1, true), TypeError);
assert.throws(() => js.total([1, -1]), TypeError);
assert.throws(() => js.weighted_slice("123"), TypeError);
const hostile = { toString() { throw new Error("unexpected string coercion"); } };
for (const bad of [null, 1, new String("a"), "\ud800", "\udfff", hostile]) {
  for (const method of [js.copies, js.shout, js.char_digest, js.without_spaces, js.low_bytes]) {
    assert.throws(() => method(bad), TypeError);
  }
  for (const method of [js.same, js.different, js.mentions, js.opens_with]) {
    assert.throws(() => method("", bad), TypeError);
    assert.throws(() => method(bad, ""), TypeError);
  }
}
// Shared inputs are not modified.
const input = [1, 2, 3];
js.total(input);
js.weighted_slice(input);
assert.deepEqual(input, [1, 2, 3]);
console.log(`Rust and JavaScript agree on ${cases.length} String and Vec cases (${panics} panics).`);
