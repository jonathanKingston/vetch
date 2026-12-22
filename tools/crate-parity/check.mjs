import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";
import { pathToFileURL } from "node:url";

const dir = process.argv[2];
const nom = await import(pathToFileURL(join(dir, "nom.mjs")));
const oxc = await import(pathToFileURL(join(dir, "oxc_data_structures.mjs")));
const selectedHints = await import(pathToFileURL(join(dir, "oxc-hints.mjs")));
const masks = await import(pathToFileURL(join(dir, "minimal-lexical.mjs")));
const phf = await import(pathToFileURL(join(dir, "phf_shared.mjs")));
const bytecount = await import(pathToFileURL(join(dir, "bytecount.mjs")));
const encoders = [];
const decoders = [];
for (const suffix of ["", "-wasm"]) {
  const encoder = await import(pathToFileURL(join(dir, `percent-encoding${suffix}.mjs`)));
  const utf8 = await import(pathToFileURL(join(dir, `utf8-windows${suffix}.mjs`)));
  assert.deepEqual(Object.keys(encoder), ["percent_encode_byte"]);
  assert.equal(encoder.percent_encode_byte.length, 1);
  assert.equal(readFileSync(join(dir, `percent-encoding${suffix}.d.mts`), "utf8").trim(),
    "export function percent_encode_byte(p0: number): string;");
  for (const bad of [-1, 256, NaN, 1.5, Infinity, null, 1n, "1", new Number(0)]) {
    assert.throws(() => encoder.percent_encode_byte(bad), RangeError);
  }
  encoders.push([encoder.percent_encode_byte, utf8.percent_encode_byte]);
  const module = await import(pathToFileURL(join(dir, `vsimd${suffix}.mjs`)));
  const tables = await import(pathToFileURL(join(dir, `tables${suffix}.mjs`)));
  assert.deepEqual(Object.keys(module), ["unhex"]);
  assert.equal(module.unhex.length, 1);
  assert.equal(readFileSync(join(dir, `vsimd${suffix}.d.mts`), "utf8").trim(),
    "export function unhex(p0: number): number;");
  assert.deepEqual(Object.keys(tables), ["bytes", "generated", "values"]);
  for (const [name, expected] of [
    ["bytes", Buffer.from("abcde")], ["values", [1, 9, 33, 255, 2]],
    ["generated", [10, 11, 12, 13, 14, 0, 1, 2]],
  ]) {
    for (const [i, value] of expected.entries()) assert.equal(tables[name](i), value);
    for (const i of [expected.length, 255]) assert.throws(() => tables[name](i), { message: "Rust panic" });
  }
  for (const fn of [module.unhex, ...Object.values(tables)]) {
    for (const bad of [-1, 256, 1.5, Infinity, NaN, 1n, "0", null]) assert.throws(() => fn(bad), RangeError);
  }
  const edited = await import(pathToFileURL(join(dir, `changed${suffix}.mjs`)));
  decoders.push([module.unhex, edited.unhex]);
}
const maskNames = ["lower_n_halfway", "lower_n_mask", "nth_bit"];
const predicates = [
  "is_alphabetic", "is_digit", "is_hex_digit", "is_oct_digit",
  "is_alphanumeric", "is_space", "is_newline",
];
assert.deepEqual(Object.keys(nom), [...predicates].sort());
assert.deepEqual(Object.keys(oxc), ["const_str_eq", "likely", "unlikely"]);
const hintDeclarations = [
  "export function likely(p0: boolean): boolean;",
  "export function unlikely(p0: boolean): boolean;",
];
assert.deepEqual(readFileSync(join(dir, "oxc_data_structures.d.mts"), "utf8").trim().split("\n").sort(), [
  "export function const_str_eq(p0: string, p1: string): boolean;",
  ...hintDeclarations,
]);
assert.deepEqual(Object.keys(selectedHints), ["likely", "unlikely"]);
assert.deepEqual(readFileSync(join(dir, "oxc-hints.d.mts"), "utf8").trim().split("\n"), hintDeclarations);
assert.deepEqual(Object.keys(masks), maskNames);
assert.deepEqual(Object.keys(phf), ["displace"]);
assert.equal(phf.displace.length, 4);

const observations = readFileSync(0, "utf8").trimEnd().split("\n");
const xid = await import(pathToFileURL(join(dir, "unicode-ident.mjs")));
assert.deepEqual(Object.keys(xid), ["is_xid_continue", "is_xid_start"]);
const xidRow = observations.shift();
assert.equal(xidRow.length, 0x110000 - 0x800);
assert.match(xidRow, /^[0-3]+$/);
let ordinal = 0;
for (let point = 0; point <= 0x10ffff; ++point) {
  if (point >= 0xd800 && point <= 0xdfff) continue;
  const scalar = String.fromCodePoint(point);
  const bits = Number(xidRow[ordinal++]);
  assert.equal(xid.is_xid_start(scalar), Boolean(bits & 1), point.toString(16));
  assert.equal(xid.is_xid_continue(scalar), Boolean(bits & 2), point.toString(16));
}
assert.equal(ordinal, xidRow.length);
console.log(`Matched native Rust on ${2 * ordinal} unicode-ident results from Cargo.`);

const rows = observations.slice(0, 256);
const words = ["", "a", "ab", "ac", "a\0b", "a\0c", "é", "e\u0301", "漢", "漢字", "😀", "😁", "a😀b", "a😀c"];
const pairs = observations.slice(256, 256 + words.length ** 2);
assert.equal(rows.length, 256);
for (const [byte, row] of rows.entries()) {
  const [input, ...results] = row.split("\t");
  assert.equal(input, String(byte));
  const encoded = results.pop();
  assert.match(encoded, /^%[0-9A-F]{2}$/);
  // Static &str crosses as an immutable string value. No address or owner identity escapes.
  for (const [encode, changed] of encoders) {
    assert.equal(encode(byte), encoded);
    assert.equal(changed(byte), ["€", "é!", "\0\"\\", "字"][byte] ?? encoded);
  }
  const decoded = results.pop();
  assert.match(decoded, /^\d+$/);
  for (const [unhex, edited] of decoders) {
    assert.equal(unhex(byte), Number(decoded), "unhex(" + byte + ")");
    assert.equal(edited(byte), decoded === "255" ? 211 : Number(decoded));
  }
  assert.equal(results.length, predicates.length);
  for (const [i, name] of predicates.entries()) {
    assert.equal(nom[name](byte), JSON.parse(results[i]), name + "(" + byte + ")");
  }
}
assert.equal(pairs.length, words.length ** 2);
for (const [i, pair] of pairs.entries()) {
  const [left, right, result, ...rest] = pair.split("\t");
  assert.equal(rest.length, 0);
  assert.equal(left, words[Math.floor(i / words.length)]);
  assert.equal(right, words[i % words.length]);
  assert.equal(oxc.const_str_eq(left, right), JSON.parse(result), JSON.stringify([left, right]));
}

const hintStart = rows.length + pairs.length;
const hints = observations.slice(hintStart, hintStart + 2);
assert.equal(hints.length, 2);
for (const [i, row] of hints.entries()) {
  const [input, likely, unlikely, ...rest] = row.split("\t");
  assert.equal(rest.length, 0);
  const cond = i === 1;
  assert.equal(input, String(cond));
  for (const mod of [oxc, selectedHints]) {
    assert.equal(mod.likely(cond), JSON.parse(likely));
    assert.equal(mod.unlikely(cond), JSON.parse(unlikely));
  }
}
for (const fn of [oxc.likely, oxc.unlikely, selectedHints.likely, selectedHints.unlikely]) {
  assert.equal(fn.length, 1);
  for (const bad of [0, 1, 1n, null, undefined, "false", new Boolean(false)]) {
    assert.throws(() => fn(bad), TypeError);
  }
}

const widths = [
  ...Array.from({ length: 66 }, (_, n) => BigInt(n)),
  127n, 128n, 255n, 256n, 1n << 32n, (1n << 53n) + 1n, 1n << 63n, (1n << 64n) - 1n,
];
const start = hintStart + hints.length;
const maskRows = observations.slice(start, start + widths.length);
assert.equal(maskRows.length, widths.length);
let panics = 0;
for (const [index, row] of maskRows.entries()) {
  const [input, ...results] = row.split("\t");
  const width = widths[index];
  assert.equal(input, String(width));
  assert.equal(results.length, maskNames.length);
  for (const [i, name] of maskNames.entries()) {
    const label = name + "(" + input + ")";
    const lastValidWidth = name === "nth_bit" ? 63n : 64n;
    assert.equal(results[i] === "panic", width > lastValidWidth, label);
    if (results[i] === "panic") {
      assert.throws(() => masks[name](width), /^Error: Rust panic$/, label);
      panics++;
    } else {
      assert.match(results[i], /^\d+$/);
      assert.equal(masks[name](width), BigInt(results[i]), label);
    }
  }
}

const displacementStart = start + widths.length;
const displacementRows = observations.slice(displacementStart, displacementStart + 10 ** 4 + 4096);
assert.equal(displacementRows.length, 10 ** 4 + 4096);
for (const row of displacementRows) {
  const fields = row.split("\t");
  assert.equal(fields.length, 5);
  for (const value of fields) assert.match(value, /^\d+$/);
  const [a, b, c, d, expected] = fields.map(Number);
  assert.equal(phf.displace(a, b, c, d), expected, row);
}
for (const bad of [-1, 2 ** 32, 1.25, NaN, Infinity, 0n]) {
  assert.throws(() => phf.displace(0, 1, 2, bad), RangeError);
}

const ptrhash = await import(pathToFileURL(join(dir, "ptrhash.mjs")));
assert.deepEqual(Object.keys(ptrhash), ["fast_reduct32", "hash_pilot"]);
assert.equal(ptrhash.fast_reduct32.length, 2);
assert.equal(ptrhash.hash_pilot.length, 2);
const reductionInputs = [0, 1, 2, 31, 65535, 65536, 2 ** 31 - 1, 2 ** 31, 2 ** 32 - 2, 2 ** 32 - 1, 255];
const wideInputs = [
  0n, 1n, 2n, 254n, 255n, 256n, 65535n, 65536n, (1n << 32n) - 1n, 1n << 32n,
  (1n << 53n) - 1n, 1n << 53n, (1n << 53n) + 1n, 1n << 63n, (1n << 64n) - 2n, (1n << 64n) - 1n,
];
let offset = displacementStart + displacementRows.length;
const checkPair = (tag, left, right, value) => {
  const fields = observations[offset++].split("\t");
  assert.deepEqual(fields.slice(0, 3), [tag, String(left), String(right)]);
  assert.equal(fields.length, 4);
  assert.match(fields[3], /^\d+$/);
  assert.equal(value, tag === "pilot" ? BigInt(fields[3]) : Number(fields[3]));
};
for (const a of reductionInputs) {
  for (const b of reductionInputs) checkPair("reduct", a, b, ptrhash.fast_reduct32(a, b));
}
for (const a of wideInputs) {
  for (const b of [0, 1, 2, 127, 128, 253, 254, 255]) checkPair("pilot", a, b, ptrhash.hash_pilot(a, b));
}
for (const bad of [-1, 2 ** 32, 1.25, NaN, Infinity, 0n]) {
  assert.throws(() => ptrhash.fast_reduct32(bad, 1), RangeError);
  assert.throws(() => ptrhash.fast_reduct32(1, bad), RangeError);
}
for (const bad of [-1n, 1n << 64n, 0, "0", null]) {
  assert.throws(() => ptrhash.hash_pilot(bad, 1), RangeError);
}
for (const bad of [-1, 256, 1.5, NaN, 0n, "1"]) {
  assert.throws(() => ptrhash.hash_pilot(0n, bad), RangeError);
}
const ptrhashCount = offset - displacementStart - displacementRows.length;
console.log(`Matched native Rust on ${ptrhashCount} guarded ptrhash cases.`);

const countRows = observations.slice(offset);
const boundaryLengths = [4, 8, 16, 32, 4 * 255, 8 * 255].flatMap(n => [n - 1, n, n + 1]);
assert.equal(countRows.length, 261 + boundaryLengths.length);
assert.deepEqual(Object.keys(bytecount), ["naive_count", "naive_count_32", "naive_num_chars"]);
for (const [index, row] of countRows.entries()) {
  const [hex, chars, ...results] = row.split("\t");
  assert.match(hex, /^(?:[0-9a-f]{2})*$/);
  if (index === 0) assert.equal(hex, "");
  if (index >= 1 && index <= 256) assert.equal(hex, (index - 1).toString(16).padStart(2, "0"));
  assert.equal(results.length, 256);
  const bytes = new Uint8Array(Buffer.from(hex, "hex"));
  if (index >= 261) assert.equal(bytes.length, boundaryLengths[index - 261]);
  const storage = new Uint8Array(bytes.length + 5).fill(0xa5);
  storage.set(bytes, 2);
  const view = storage.subarray(2, bytes.length + 2);
  assert.match(chars, /^\d+$/);
  assert.equal(bytecount.naive_num_chars(view), Number(chars));
  for (const [needle, result] of results.entries()) {
    assert.match(result, /^\d+$/);
    assert.equal(bytecount.naive_count(view, needle), Number(result));
    assert.equal(bytecount.naive_count_32(view, needle), Number(result));
  }
  assert.deepEqual(view, bytes);
}
for (const count of Object.values(bytecount)) {
  for (const bad of [null, {}, [], new Uint16Array(2)]) {
    assert.throws(() => count(bad, 1), TypeError);
  }
}
for (const count of [bytecount.naive_count, bytecount.naive_count_32]) {
  for (const bad of [-1, 256, 1.5, NaN, null, "0", 0n]) {
    assert.throws(() => count(new Uint8Array(), bad), RangeError);
  }
}

// A filter must read each byte once, including those that fail the predicate.
const reads = [];
const live = Object.create(Uint8Array.prototype, { length: { value: 4 } });
for (const [index, value] of [0x80, 0xf0, 0xff, 0xbf].entries()) {
  Object.defineProperty(live, index, { get() { reads.push(index); return value; } });
}
assert.equal(bytecount.naive_num_chars(live), 2);
assert.deepEqual(reads, [0, 1, 2, 3]);

for (const name of predicates) {
  for (const value of [-1, 256, 1.5, NaN, "32", undefined, null, 0n]) {
    assert.throws(() => nom[name](value), RangeError);
  }
}
for (const value of ["\ud800", "\udfff", 0, null]) {
  assert.throws(() => oxc.const_str_eq(value, ""), TypeError);
  assert.throws(() => oxc.const_str_eq("", value), TypeError);
}
for (const name of maskNames) {
  for (const bad of [-1n, 1n << 64n, 1, 1.5, NaN, "1", undefined, null]) {
    assert.throws(() => masks[name](bad), RangeError);
  }
}
console.log(`Matched native Rust on ${rows.length * predicates.length} nom byte cases, ` +
  `${rows.length * encoders.length} percent-encoding lookups and ` +
  `${rows.length * decoders.length} vsimd lookups across two targets, ${pairs.length} Oxc string pairs, ` +
  `${hints.length * 2} Oxc branch hints in both modules, ${maskRows.length * maskNames.length} minimal-lexical masks ` +
  `(${panics} panics), ${displacementRows.length} phf_shared displacements and ` +
  `${countRows.length * 512} bytecount folds plus ${countRows.length} filtered counts. Invalid JS inputs refused.`);
