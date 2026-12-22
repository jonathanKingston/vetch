import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

const [emitted, pointerBytes, ...names] = process.argv.slice(2);
assert.ok(["4", "8"].includes(pointerBytes));
const usize = pointerBytes === "4" ? "number" : "number | bigint";
const module = await import(pathToFileURL(emitted));
assert.deepEqual(Object.keys(module), [...names].sort());
const native = names.filter(n => !n.includes("_copied_"));
const copied = name => name.replace(/^(bytes|text)_(any|all)_/, "$1_copied_$2_");
const pairs = native.filter(n => copied(n) !== n);
assert.equal(pairs.length, 32);
assert.deepEqual(names.filter(n => n.includes("_copied_")).sort(), pairs.map(copied).sort());
const groups = {
  bytes: native.filter(n => n.startsWith("bytes_")),
  text: native.filter(n => n.startsWith("text_")),
};
assert.equal(groups.bytes.length, 62);
assert.equal(groups.bytes.filter(n => n.startsWith("bytes_collect_")).length, 4);
assert.equal(groups.bytes.filter(n => n.startsWith("bytes_sum_")).length, 6);
assert.equal(groups.bytes.filter(n => n.startsWith("bytes_position_")).length, 10);
assert.equal(groups.bytes.filter(n => n.startsWith("bytes_rposition_")).length, 10);
assert.equal(groups.bytes.filter(n => n.startsWith("bytes_count_")).length, 6);
assert.equal(groups.text.length, 18);
assert.equal(groups.text.filter(n => n.startsWith("text_position_")).length, 6);
assert.equal(groups.text.filter(n => n.startsWith("text_rposition_")).length, 6);
const signatures = readFileSync(emitted.replace(/\.mjs$/, ".d.mts"), "utf8").trimEnd().split("\n");
const expected = names.map(name => {
  const first = name.startsWith("bytes_") ? "Uint8Array" : "string";
  const type = name.split("_").at(-1);
  const args = type === "char" ? ", p1: string" : ["u8", "u32"].includes(type) ? ", p1: number" : "";
  const params = name.endsWith("_first_pair") ? `p0: number, p1: number, p2: ${first}`
    : type === "pair" ? `p0: ${first}, p1: number, p2: number`
    : /^bytes_r?position_first_/.test(name) ? "p0: number, p1: Uint8Array" : `p0: ${first}${args}`;
  const result = /^(bytes|text)_r?position_/.test(name) ? `null | { value: ${usize} }`
    : name.startsWith("bytes_sum_usize_") ? usize
    : name.startsWith("bytes_sum_") ? "number"
    : name.startsWith("bytes_collect_") ? "Array<number>"
    : name.startsWith("bytes_count_") ? usize : "boolean";
  return `export function ${name}(${params}): ${result};`;
});
assert.deepEqual(signatures.sort(), expected.sort());
const lines = readFileSync(0, "utf8").trimEnd().split("\n");
const parsers = lines.splice(261 * 8 + 12 * 256);
assert.equal(lines.length, 261 * 8 + 12 * 256);
assert.equal(parsers.length, 24);
for (const line of parsers) {
  const [kind, text, part, rest] = line.split("\t");
  assert.equal(kind, "nom");
  // The consumed prefix contains only ASCII digits, so its byte offsets
  // can index this JS string. For an all-zero run, nom keeps one zero.
  const first = module.text_position_ne_ascii_zero(text).value;
  const count = module.text_position_outside_digits(text.slice(first)).value;
  const end = first + count;
  assert.equal(text.slice(count === 0 ? first - 1 : first, end), part);
  assert.equal(text.slice(end), rest);
}
let checked = 0;
let copies = 0;
let fromNom = 0;
let positions = 0;
let sums = 0;
let collections = 0;
let overflows = 0;
for (const line of lines) {
  const [kind, hex, byte, ...fields] = line.split("\t");
  const data = Buffer.from(hex, "hex");
  const storage = new Uint8Array(data.length + 3).fill(0xa5);
  storage.set(data, 1);
  const input = kind === "bytes" ? storage.subarray(1, data.length + 1) : data.toString("utf8");
  const needle = Number(byte);
  const other = (3 * needle) & 255;
  const args = { u8: needle, u32: 0xff000000 + needle, char: String.fromCodePoint(0x1f900 + needle) };
  assert.equal(groups[kind].length, fields.length);
  for (const [i, name] of groups[kind].entries()) {
    const type = name.split("_").at(-1);
    if (name.startsWith("bytes_sum_")) {
      sums++;
      if (fields[i] === "panic") {
        assert.ok(name.startsWith("bytes_sum_u8_"));
        assert.throws(() => module[name](input), /^Error: Rust panic$/);
        overflows++;
        checked++;
        continue;
      }
    }
    const result = name.endsWith("_first_pair") ? module[name](needle, other, input)
      : type === "pair" ? module[name](input, needle, other)
      : /^bytes_r?position_first_/.test(name) ? module[name](needle, input)
      : Object.hasOwn(args, type) ? module[name](input, args[type]) : module[name](input);
    const expected = JSON.parse(fields[i]);
    if (/^(bytes|text)_r?position_/.test(name)) {
      assert.deepEqual(result, expected === null ? null : { value: expected }, name + " " + line);
      positions++;
    } else if (name.startsWith("bytes_collect_")) {
      assert.deepEqual(result, expected, name + " " + line);
      collections++;
    } else {
      assert.equal(result, expected, name + " " + line);
    }
    if (copied(name) !== name) {
      const fn = module[copied(name)];
      assert.equal(Object.hasOwn(args, type) ? fn(input, args[type]) : fn(input), expected, copied(name));
      copies++;
    }
    if (["bytes_any_eq_char", "bytes_any_eq_u8", "text_any_find_u8"].includes(name)) fromNom++;
    checked++;
  }
  if (kind === "bytes") assert.deepEqual(input, new Uint8Array(data));
}
assert.equal(positions, 78624);
assert.equal(checked, 184752);
assert.equal(copies, 72720);
assert.equal(collections, 8352);
assert.equal(sums, 12528);
assert.equal(overflows, 48);
assert.equal(fromNom, 7248);
// Exactly (2^32 - 1) / 255 maximal bytes followed by one more unit.
// Only 64-bit usize can accept the last addition.
const edge = 0xffffffff / 255;
const large = new Uint8Array(edge + 1).fill(255);
large[edge] = 1;
assert.equal(module.bytes_sum_u32_copy(large.subarray(0, edge)), 0xffffffff);
assert.throws(() => module.bytes_sum_u32_deref(large), /^Error: Rust panic$/);
if (pointerBytes === "4") {
  assert.throws(() => module.bytes_sum_usize_copy(large), /^Error: Rust panic$/);
} else {
  assert.equal(module.bytes_sum_usize_copy(large), 0x100000000);
}
const {
  bytes_any_eq_u8: contains_byte, bytes_all_lt_u8: all_below, bytes_any_ne_zero: any_nonzero,
  bytes_position_eq_u8: find, bytes_position_first_eq_u8: memchr, bytes_position_ne_u8: differs,
  bytes_rposition_eq_u8: rfind, bytes_rposition_first_eq_u8: memrchr, bytes_rposition_ne_u8: lastDifferent,
  bytes_position_first_pair: memchr2, bytes_rposition_first_pair: memrchr2,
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
reads([], [], bytes => {
  assert.equal(module.bytes_copied_any_eq_star(bytes), false);
  assert.equal(module.bytes_copied_all_lt_u8(bytes, 0), true);
});
reads([1, 2, 3], [0, 1], bytes => assert.equal(module.bytes_copied_any_eq_u8(bytes, 2), true));
reads([1, 2, 3], [0, 1], bytes => assert.equal(module.bytes_copied_all_lt_u8(bytes, 2), false));
reads([97, 123, 98], [0, 1], bytes => assert.equal(module.bytes_copied_all_lower(bytes), false));
reads([0, 65, 66], [0, 1], bytes => assert.equal(any_upper(bytes), true));
reads([97, 123, 98], [0, 1], bytes => assert.equal(all_lower(bytes), false));
reads([0, 1, 0, 1], [0, 1, 2, 3], bytes => assert.equal(module.bytes_count_plain_ne(bytes), 2));
reads([0, 127, 255], [0, 1, 2], bytes => assert.equal(module.bytes_sum_usize_copy(bytes), 382));
reads([0, 127, 255], [0, 1, 2], bytes => assert.deepEqual(module.bytes_collect_u32_copy(bytes), [0, 127, 255]));
for (const name of groups.bytes.filter(n => n.startsWith("bytes_collect_"))) {
  const bytes = new Uint8Array([1, 2, 3]);
  const first = module[name](bytes);
  const second = module[name](bytes);
  bytes[1] = 42;
  first[0] = 99;
  assert.deepEqual(first, [99, 2, 3]);
  assert.deepEqual(second, [1, 2, 3]);
  assert.deepEqual([...bytes], [1, 42, 3]);
  assert.notEqual(module[name](new Uint8Array()), module[name](new Uint8Array()));
  assert.throws(() => module[name](shrinking()), /^Error: Rust panic$/);
  // Only wasm32 rejects exact-size collect above isize::MAX bytes.
  // Stop at the first read to exercise either side without a huge array.
  const limit = name.startsWith("bytes_collect_u8_") ? 2 ** 31 : 2 ** 29;
  const firstRead = new Error("first byte");
  const run = length => () => module[name](Object.create(Uint8Array.prototype, {
    length: { value: length }, 0: { get() { throw firstRead; } },
  }));
  assert.throws(run(limit - 1), error => error === firstRead);
  if (pointerBytes === "4") {
    assert.throws(run(limit), /^Error: Rust panic$/);
  } else {
    assert.throws(run(limit), error => error === firstRead);
  }
  assert.throws(run(2 ** 32), TypeError);
}
reads([255, 1, 2], [0, 1], bytes => assert.throws(() => module.bytes_sum_u8_deref(bytes), /^Error: Rust panic$/));
// `str::as_bytes` permits a hit inside a code point, even when the
// returned offset cannot be used to split the input as a Rust string.
assert.deepEqual(module.text_position_first_pair(0x80, 0xa6, "🦀a🦀"), { value: 2 });
assert.deepEqual(module.text_rposition_pair("🦀a🦀", 0x80, 0xa6), { value: 8 });
assert.deepEqual(module.text_position_pair("e\u0301漢", 0xe6, 0xe6), { value: 3 });
assert.deepEqual(module.text_position_eq_u8("🦀a🦀", 0xa6), { value: 2 });
assert.deepEqual(module.text_rposition_eq_u8("🦀a🦀", 0xa6), { value: 7 });
assert.deepEqual(module.text_position_eq_u8("e\u0301漢", 0xe6), { value: 3 });
assert.deepEqual(module.text_position_ne_ascii_zero("000🦀"), { value: 3 });
assert.deepEqual(module.text_rposition_ne_ascii_zero("🦀000"), { value: 3 });
assert.equal(module.text_position_outside_digits("01990"), null);
assert.deepEqual(module.text_position_outside_digits("09/0"), { value: 2 });
assert.deepEqual(module.text_rposition_outside_digits("0:90"), { value: 1 });
reads([48, 57, 58, 0], [0, 1, 2], bytes =>
  assert.deepEqual(module.bytes_position_outside_digits(bytes), { value: 2 }));
reads([0, 47, 48, 57], [3, 2, 1], bytes =>
  assert.deepEqual(module.bytes_rposition_outside_digits(bytes), { value: 1 }));
reads([128, 191, 160], [0, 1, 2], bytes =>
  assert.equal(module.bytes_position_outside_continuation(bytes), null));
reads([1, 8, 7, 2], [0, 1], bytes => assert.deepEqual(memchr2(7, 8, bytes), { value: 1 }));
reads([1, 8, 7, 2], [3, 2], bytes => assert.deepEqual(memrchr2(7, 8, bytes), { value: 2 }));
reads([1, 7, 7, 2], [0, 1], bytes => assert.deepEqual(memchr2(7, 7, bytes), { value: 1 }));
reads([1, 7, 7, 2], [3, 2], bytes => assert.deepEqual(memrchr2(7, 7, bytes), { value: 2 }));
reads([0, 1], [0, 1], bytes => assert.equal(memchr2(7, 8, bytes), null));
reads([], [], bytes => assert.equal(memchr(9, bytes), null));
reads([9, 2, 9], [0], bytes => assert.deepEqual(find(bytes, 9), { value: 0 }));
reads([2, 9, 9], [0, 1], bytes => assert.deepEqual(memchr(9, bytes), { value: 1 }));
reads([9, 9, 2, 9], [0, 1, 2], bytes => assert.deepEqual(differs(bytes, 9), { value: 2 }));
reads([9, 9, 9], [0, 1, 2], bytes => assert.equal(differs(bytes, 9), null));
reads([], [], bytes => assert.equal(memrchr(9, bytes), null));
reads([9, 2, 9], [2], bytes => assert.deepEqual(rfind(bytes, 9), { value: 2 }));
reads([9, 9, 2], [2, 1], bytes => assert.deepEqual(memrchr(9, bytes), { value: 1 }));
reads([9, 2, 2], [2, 1, 0], bytes => assert.deepEqual(memrchr(9, bytes), { value: 0 }));
reads([9, 2, 9, 9], [3, 2, 1], bytes => assert.deepEqual(lastDifferent(bytes, 9), { value: 1 }));
reads([9, 9, 9], [2, 1, 0], bytes => assert.equal(lastDifferent(bytes, 9), null));
// A live view can shrink between indexed reads. A hit bypasses the next
// bounds check. A miss must still trap before reading an invalid byte.
function shrinking(reverse = false) {
  let shrunk = false;
  return Object.create(Uint8Array.prototype, {
    length: { get() { return shrunk ? 0 : 2; } },
    [reverse ? 1 : 0]: { get() { shrunk = true; return 7; } },
    [reverse ? 0 : 1]: { get() { assert.fail("read past shrunken view"); } },
  });
}
assert.deepEqual(memchr2(8, 7, shrinking()), { value: 0 });
assert.deepEqual(memrchr2(8, 7, shrinking(true)), { value: 1 });
assert.throws(() => memchr2(8, 9, shrinking()), /^Error: Rust panic$/);
assert.throws(() => memrchr2(8, 9, shrinking(true)), /^Error: Rust panic$/);
assert.deepEqual(find(shrinking(), 7), { value: 0 });
assert.throws(() => memchr(9, shrinking()), /^Error: Rust panic$/);
assert.deepEqual(memrchr(7, shrinking(true)), { value: 1 });
assert.throws(() => rfind(shrinking(true), 9), /^Error: Rust panic$/);
assert.throws(() => module.bytes_sum_u32_copy(shrinking()), /^Error: Rust panic$/);
// Exercise the largest admitted length without allocating a 4 GiB array.
const huge = length => Object.create(Uint8Array.prototype, {
  length: { value: length }, 0: { value: 7 }, 1: { get() { assert.fail("read beyond first match"); } },
  [length - 1]: { value: 7 }, [length - 2]: { get() { assert.fail("read beyond last match"); } },
});
assert.equal(module.bytes_copied_any_eq_u8(huge(0xffffffff), 7), true);
assert.equal(module.bytes_copied_all_ne_u8(huge(0xffffffff), 7), false);
assert.throws(() => module.bytes_copied_any_eq_u8(huge(0x100000000), 7), TypeError);
assert.deepEqual(memchr(7, huge(0xffffffff)), { value: 0 });
assert.throws(() => find(huge(0x100000000), 7), TypeError);
assert.deepEqual(memrchr(7, huge(0xffffffff)), { value: 0xfffffffe });
assert.throws(() => rfind(huge(0x100000000), 7), TypeError);
for (const bad of [undefined, [], {}, null, new Int8Array(), new Uint16Array()]) {
  assert.throws(() => module.bytes_copied_any_eq_star(bad), TypeError);
  assert.throws(() => any_nonzero(bad), TypeError);
  assert.throws(() => find(bad, 7), TypeError);
  assert.throws(() => memchr2(7, 8, bad), TypeError);
  assert.throws(() => memchr(7, bad), TypeError);
  assert.throws(() => memrchr(7, bad), TypeError);
  assert.throws(() => module.bytes_sum_usize_deref(bad), TypeError);
  assert.throws(() => module.bytes_collect_u8_copy(bad), TypeError);
}
for (const bad of [-1, 256, 1.5, 0n, NaN, "1"]) {
  assert.throws(() => module.bytes_copied_all_lt_u8(new Uint8Array(), bad), RangeError);
  assert.throws(() => contains_byte(new Uint8Array(), bad), RangeError);
  assert.throws(() => module.text_position_eq_u8("", bad), RangeError);
  assert.throws(() => find(new Uint8Array(), bad), RangeError);
  assert.throws(() => memchr2(bad, 8, new Uint8Array()), RangeError);
  assert.throws(() => memrchr2(7, bad, Uint8Array.of(7)), RangeError);
  assert.throws(() => memchr(bad, new Uint8Array()), RangeError);
  assert.throws(() => memrchr(bad, new Uint8Array()), RangeError);
}
for (const bad of ["", "ab", "e\u0301", "\ud800", null, 65]) {
  assert.throws(() => find_token(new Uint8Array(), bad), TypeError);
}
for (const bad of ["\ud800", "\udfff", null, 0]) {
  assert.throws(() => underscores(bad), TypeError);
  assert.throws(() => module.text_position_outside_digits(bad), TypeError);
  assert.throws(() => module.text_position_first_pair(7, 8, bad), TypeError);
  assert.throws(() => module.text_rposition_eq_u8(bad, 42), TypeError);
  assert.throws(() => contains_text_byte(bad, 0), TypeError);
}
for (const bad of [-1, 2 ** 32, 1.5, 0n, NaN, "1"]) {
  assert.throws(() => module.bytes_any_ge_u32(new Uint8Array(), bad), RangeError);
}
console.log(`Byte iterators matched ${checked + copies} native results including ${copies} copied predicates, ${fromNom} nom FindToken, ${positions} position calls, ${sums} sums and ${collections} collections. ` +
  `Matched ${parsers.length} nom parser cases. Short-circuit reads and malformed inputs checked.`);
