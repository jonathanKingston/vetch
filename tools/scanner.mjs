import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { gzipSync } from "node:zlib";
import { checkLegacyScanner } from "./cli_parity/profiles.mjs";
import { scan as handwritten } from "./scanner_reference.mjs";

const [native, installed, oracle, ordinary, readable, legacyDefault, legacyReadable,
  scalarFile, addFile] = process.argv.slice(2);
const scanners = new Map([["handwritten", handwritten]]);
for (const file of [installed, ordinary, readable, oracle, legacyDefault, legacyReadable]) {
  const { scan } = await import(pathToFileURL(file));
  scanners.set(file, scan);
}
assert.equal(scanners.size, 7, "expected six distinct scanner files and the handwritten reference");
// Only the historical emitter owns the legacy private name and byte pins.
checkLegacyScanner(oracle);
assert.equal(scanners.get(oracle).name, "$f_scan");
assert.equal(scanners.get(oracle).length, 3);
assert.equal(scanners.get(installed).length, 3);
const inputCases = [];

function add(text, phase = 0, headings = 0) {
  const bytes = Buffer.from(text, "utf8");
  inputCases.push({ phase, headings, chunks: [bytes] });
  inputCases.push({ phase, headings, chunks: Array.from(bytes, byte => Buffer.of(byte)) });
  for (let split = 0; split <= bytes.length; split++) {
    inputCases.push({ phase, headings, chunks: [bytes.subarray(0, split), bytes.subarray(split)] });
  }
}

add("");
add("# Heading\nbody\n# Next\n");
add("# \n## other\n # indented\n#no space\n#");
add("# Hé🦀\r\n# Next\n");
add("\0# mid-line\n# end");
add(" heading\n", 1, 32);
add("# third", 2, 2);
add("# overflow", 0, 0xffffffff);
add("body\n#", 0, 0xffffffff);

const request = inputCases.map(({ phase, headings, chunks }) => [
  phase, headings, ...chunks.map(chunk => chunk.length ? chunk.toString("hex") : "-"),
].join(" "));
const expected = execFileSync(native, { encoding: "utf8", input: request.join("\n") + "\n" })
  .trim().split("\n");
assert.equal(expected.length, inputCases.length);

function run(scan, input) {
  let { phase, headings } = input;
  try {
    for (const chunk of input.chunks) {
      ({ phase, headings } = scan(chunk, phase, headings));
    }
    return `${phase} ${headings}`;
  } catch (error) {
    assert.match(String(error), /^Error: Rust panic$/);
    return "panic";
  }
}

for (const [name, scan] of scanners) {
  for (const [index, input] of inputCases.entries()) {
    assert.equal(run(scan, input), expected[index], `${name}: ${request[index]}`);
  }
  if (name === "handwritten") continue;
  assert.deepEqual(scan(Buffer.from("# first\n## skipped\n# last"), 0, 0), {phase: 2, headings: 2});
  assert.throws(() => scan([35, 32], 0, 0), /^TypeError: Expected a Rust byte slice$/);
  assert.throws(() => scan(Uint8Array.of(), -1, 0), /^RangeError: Expected a Rust u32$/);
}
console.log(`Rust, installed and ordinary shared scanners, legacy variants and handwritten JS agree on ${inputCases.length} chunkings.`);

// Keep the original code-shape and size checks on the historical renderer.
const legacy = readFileSync(oracle);
const raw = readFileSync(legacyDefault);
const reference = readFileSync(new URL("./scanner_reference.mjs", import.meta.url));
const scalar = readFileSync(scalarFile);
const addition = readFileSync(addFile);
const full = readFileSync(legacyReadable);
const shipped = readFileSync(installed);
assert.match(legacy.toString(), /while \(offset < chunk.length\)/);
assert.match(legacy.toString(), /byte = chunk\[offset\];\s+offset \+= 1;/);
assert.doesNotMatch(legacy.toString(), /\$index\(|\$add\(offset/);
assert.match(legacy.toString(), /if \(phase === 1\)/);
assert.doesNotMatch(legacy.toString(), /subU32|ltU32|gtU32/);
for (const [label, bytes] of [
  ["Installed compact scanner", shipped],
  ["Ordinary shared scanner", readFileSync(ordinary)],
  ["Legacy default scanner", raw], ["Legacy readable scanner", legacy],
  ["Legacy readable scanner + add-only runtime", Buffer.concat([legacy, addition])],
  ["Legacy readable scanner using full scalar", full],
  ["Legacy readable scanner + full scalar runtime", Buffer.concat([full, scalar])],
  ["Handwritten scanner", reference],
]) {
  console.log(`${label}: ${bytes.length} bytes raw, ${gzipSync(bytes).length} bytes gzipped`);
}
assert.ok(legacy.length < raw.length, "legacy readable emission should shrink the default scanner");
assert.ok(legacy.length + addition.length <= 2048, "legacy scanner exceeded its 2 KiB budget");
assert.ok(shipped.length + addition.length <= 2048, "installed scanner exceeded its 2 KiB budget");
