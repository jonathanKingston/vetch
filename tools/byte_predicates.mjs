import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [emitted, pointerBytes, ...names] = process.argv.slice(2);
assert.ok(["4", "8"].includes(pointerBytes));
const usize = pointerBytes === "4" ? "number" : "number | bigint";
const module = await import(pathToFileURL(emitted));
assert.deepEqual(Object.keys(module), [...names].sort());
const groups = {
  bytes: names.filter(n => n.startsWith("bytes_")),
  text: names.filter(n => n.startsWith("text_")),
};
assert.equal(groups.bytes.length, 38);
assert.equal(groups.bytes.filter(n => n.startsWith("bytes_position_")).length, 6);
assert.equal(groups.bytes.filter(n => n.startsWith("bytes_count_")).length, 6);
assert.equal(groups.text.length, 6);
const signatures = readFileSync(emitted.replace(/\.mjs$/, ".d.mts"), "utf8").trimEnd().split("\n");
const expected = names.map(name => {
  const first = name.startsWith("bytes_") ? "Uint8Array" : "string";
  const type = name.split("_").at(-1);
  const args = type === "char" ? ", p1: string" : ["u8", "u32"].includes(type) ? ", p1: number" : "";
  const params = name.startsWith("bytes_position_first_") ? "p0: number, p1: Uint8Array" : `p0: ${first}${args}`;
  const result = name.startsWith("bytes_position_") ? `null | { value: ${usize} }`
    : name.startsWith("bytes_count_") ? usize : "boolean";
  return `export function ${name}(${params}): ${result};`;
});
assert.deepEqual(signatures.sort(), expected.sort());
const lines = readFileSync(0, "utf8").trimEnd().split("\n");
assert.equal(lines.length, 261 * 8 + 12 * 256);
let checked = 0;
let fromNom = 0;
let positions = 0;
for (const line of lines) {
  const [kind, hex, byte, ...fields] = line.split("\t");
  const data = Buffer.from(hex, "hex");
  const storage = new Uint8Array(data.length + 3).fill(0xa5);
  storage.set(data, 1);
  const input = kind === "bytes" ? storage.subarray(1, data.length + 1) : data.toString("utf8");
  const needle = Number(byte);
  const args = { u8: needle, u32: 0xff000000 + needle, char: String.fromCodePoint(0x1f900 + needle) };
  assert.equal(groups[kind].length, fields.length);
  for (const [i, name] of groups[kind].entries()) {
    const type = name.split("_").at(-1);
    const result = name.startsWith("bytes_position_first_") ? module[name](needle, input)
      : Object.hasOwn(args, type) ? module[name](input, args[type]) : module[name](input);
    const expected = JSON.parse(fields[i]);
    if (name.startsWith("bytes_position_")) {
      assert.deepEqual(result, expected === null ? null : { value: expected }, name + " " + line);
      positions++;
    } else {
      assert.equal(result, expected, name + " " + line);
    }
    if (["bytes_any_eq_char", "bytes_any_eq_u8", "text_any_find_u8"].includes(name)) fromNom++;
    checked++;
  }
  if (kind === "bytes") assert.deepEqual(input, new Uint8Array(data));
}
assert.equal(positions, 12528);
assert.equal(checked, 97776);
assert.equal(fromNom, 7248);
const {
  bytes_any_eq_u8: contains_byte, bytes_all_lt_u8: all_below, bytes_any_ne_zero: any_nonzero,
  bytes_position_eq_u8: find, bytes_position_first_eq_u8: memchr, bytes_position_ne_u8: differs,
  bytes_any_eq_char: find_token, bytes_any_upper: any_upper, bytes_all_lower: all_lower,
  text_all_eq_uscore: underscores, text_any_find_u8: contains_text_byte,
} = module;

// Each successful step observes one byte. The first decisive predicate
// terminates iteration immediately, even with observable JS accessors.
function reads(bytes, expected, run) {
  const seen = [];
  const input = Object.create(Uint8Array.prototype, { length: { value: bytes.length } });
  for (const [i, value] of bytes.entries()) {
    Object.defineProperty(input, i, { get() { seen.push(i); return value; } });
  }
  run(input);
  assert.deepEqual(seen, expected);
}
reads([], [], bytes => {
  assert.equal(contains_byte(bytes, 0), false);
  assert.equal(all_below(bytes, 0), true);
});
reads([1, 2, 3], [0, 1], bytes => assert.equal(contains_byte(bytes, 2), true));
reads([1, 2, 3], [0, 1], bytes => assert.equal(all_below(bytes, 2), false));
reads([0, 65, 66], [0, 1], bytes => assert.equal(any_upper(bytes), true));
reads([97, 123, 98], [0, 1], bytes => assert.equal(all_lower(bytes), false));
reads([0, 1, 0, 1], [0, 1, 2, 3], bytes => assert.equal(module.bytes_count_plain_ne(bytes), 2));
reads([], [], bytes => assert.equal(memchr(9, bytes), null));
reads([9, 2, 9], [0], bytes => assert.deepEqual(find(bytes, 9), { value: 0 }));
reads([2, 9, 9], [0, 1], bytes => assert.deepEqual(memchr(9, bytes), { value: 1 }));
reads([9, 9, 2, 9], [0, 1, 2], bytes => assert.deepEqual(differs(bytes, 9), { value: 2 }));
reads([9, 9, 9], [0, 1, 2], bytes => assert.equal(differs(bytes, 9), null));
// A live view can shrink between indexed reads. A hit bypasses the next
// bounds check. A miss must still trap before reading an invalid byte.
function shrinking() {
  let shrunk = false;
  return Object.create(Uint8Array.prototype, {
    length: { get() { return shrunk ? 0 : 2; } },
    0: { get() { shrunk = true; return 7; } },
    1: { get() { assert.fail("read past shrunken view"); } },
  });
}
assert.deepEqual(find(shrinking(), 7), { value: 0 });
assert.throws(() => memchr(9, shrinking()), /^Error: Rust panic$/);
// Exercise the largest admitted length without allocating a 4 GiB array.
const huge = length => Object.create(Uint8Array.prototype, {
  length: { value: length }, 0: { value: 7 }, 1: { get() { assert.fail("read beyond first match"); } },
});
assert.deepEqual(memchr(7, huge(0xffffffff)), { value: 0 });
assert.throws(() => find(huge(0x100000000), 7), TypeError);
for (const bad of [undefined, [], {}, null, new Int8Array(), new Uint16Array()]) {
  assert.throws(() => any_nonzero(bad), TypeError);
  assert.throws(() => find(bad, 7), TypeError);
  assert.throws(() => memchr(7, bad), TypeError);
}
for (const bad of [-1, 256, 1.5, 0n, NaN, "1"]) {
  assert.throws(() => contains_byte(new Uint8Array(), bad), RangeError);
  assert.throws(() => find(new Uint8Array(), bad), RangeError);
  assert.throws(() => memchr(bad, new Uint8Array()), RangeError);
}
for (const bad of ["", "ab", "e\u0301", "\ud800", null, 65]) {
  assert.throws(() => find_token(new Uint8Array(), bad), TypeError);
}
for (const bad of ["\ud800", "\udfff", null, 0]) {
  assert.throws(() => underscores(bad), TypeError);
  assert.throws(() => contains_text_byte(bad, 0), TypeError);
}
for (const bad of [-1, 2 ** 32, 1.5, 0n, NaN, "1"]) {
  assert.throws(() => module.bytes_any_ge_u32(new Uint8Array(), bad), RangeError);
}
console.log(`Byte iterators matched ${checked} native results including ${fromNom} nom FindToken and ${positions} position calls. ` +
  "Short-circuit reads and malformed inputs checked.");
