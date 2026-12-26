import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";
import { gzipSync } from "node:zlib";
import { scan as handwritten } from "./scanner_reference.mjs";

const [native, emittedFile, baselineFile, scalarFile, sharedFile, addFile] = process.argv.slice(2);
const { scan: emitted } = await import(pathToFileURL(emittedFile));
const { scan: baseline } = await import(pathToFileURL(baselineFile));
const { scan: shared } = await import(pathToFileURL(sharedFile));
// The public binding stays scan; Function.name exposes the private spelling.
assert.equal(emitted.name, "$f_scan");
assert.equal(emitted.length, 3);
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

for (const [index, input] of inputCases.entries()) {
  for (const scan of [emitted, shared, baseline, handwritten]) {
    assert.equal(run(scan, input), expected[index], request[index]);
  }
}
assert.deepEqual(emitted(Buffer.from("# first\n## skipped\n# last"), 0, 0), {phase: 2, headings: 2});
assert.throws(() => emitted([35, 32], 0, 0), /^TypeError: Expected a Rust byte slice$/);
assert.throws(() => emitted(Uint8Array.of(), -1, 0), /^RangeError: Expected a Rust u32$/);
console.log(`Rust, both runtime variants, default emission, and handwritten JS agree on ${inputCases.length} chunkings.`);

const readable = readFileSync(emittedFile);
const raw = readFileSync(baselineFile);
const reference = readFileSync(new URL("./scanner_reference.mjs", import.meta.url));
const scalar = readFileSync(scalarFile);
const addition = readFileSync(addFile);
const sharedBytes = readFileSync(sharedFile);
assert.match(readable.toString(), /while \(offset < chunk.length\)/);
assert.match(readable.toString(), /byte = chunk\[offset\];\s+offset \+= 1;/);
assert.doesNotMatch(readable.toString(), /\$index\(|\$add\(offset/);
assert.match(readable.toString(), /if \(phase === 1\)/);
assert.doesNotMatch(readable.toString(), /subU32|ltU32|gtU32/);
for (const [label, bytes] of [
  ["Default scanner", raw], ["Readable scanner", readable],
  ["Readable scanner + add-only runtime", Buffer.concat([readable, addition])],
  ["Readable scanner using shared scalar", sharedBytes],
  ["Readable scanner + full scalar runtime", Buffer.concat([sharedBytes, scalar])],
  ["Handwritten scanner", reference],
]) {
  console.log(`${label}: ${bytes.length} bytes raw, ${gzipSync(bytes).length} bytes gzipped`);
}
assert.ok(readable.length < raw.length, "readable emission should shrink the default scanner");
assert.ok(readable.length + addition.length <= 2048, "standalone scanner exceeded its 2 KiB budget");
