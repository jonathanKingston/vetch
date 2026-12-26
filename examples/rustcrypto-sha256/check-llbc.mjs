// Re-emit from the single structured LLBC file in isolation. A missing
// dependency body must fail. A changed padding byte must affect execution.
import { llbcDecls, llbcPath } from '../../tools/llbc.mjs';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';

const entry = process.argv[2];
const source = JSON.parse(readFileSync(entry.replace(/\.mjs$/, '.llbc')));
const functionSlots = llbcDecls(source.translated.fun_decls);
const decls = functionSlots.filter(Boolean);
const name = d => llbcPath(d.item_meta.name).flatMap(p => p.Ident ? [p.Ident[0]] : []).join('::');
const compiler = fileURLToPath(new URL('../../target/compact-scanner/debug/llbc-emit-js', import.meta.url));
const config = fileURLToPath(new URL('digest.json', import.meta.url));
const code = readFileSync(entry, 'utf8');
function body(path) {
  const decl = decls.find(d => name(d) === path);
  assert.equal(decl?.item_meta.is_local, false, path);
  assert(decl.body.Structured, path);
  assert(code.includes('// ' + path + '\nfunction $f' + decl.def_id + '('), path);
  return decl;
}
for (const path of [
  'digest::digest::digest', 'generic_array::generate::call_mut',
  'block_buffer::digest_blocks', 'block_buffer::digest_pad',
  'sha2::core_api::finalize_variable_core', 'sha2::sha256::compress256',
  'sha2::sha256::soft::compress', 'sha2::sha256::soft::sha256_digest_round_x2',
]) body(path);

const dir = mkdtempSync(join(tmpdir(), 'vetch-llbc-'));
try {
  const file = join(dir, 'input.llbc');
  function emit(label, error) {
    const output = join(dir, label + '.mjs');
    writeFileSync(file, JSON.stringify(source));
    const run = spawnSync(compiler, [file, output, config], { encoding: 'utf8', cwd: dir });
    if (error) {
      assert.equal(run.status, 1);
      assert.match(run.stderr, error);
      assert(!existsSync(output));
    } else {
      assert.equal(run.status, 0, run.stderr);
    }
    return output;
  }
  assert.equal(readFileSync(emit('original'), 'utf8'), code);
  const compress = body('sha2::sha256::soft::compress').body.Structured.body;
  const outer = compress.statements.find(s => s.kind.Loop).kind.Loop;
  const inner = outer.statements.find(s => s.kind.Loop).kind.Loop.statements;
  const calls = path => s => s.kind.Call && name(
    functionSlots[s.kind.Call.call.func.Regular.kind.Fun]) === path;
  const decode = inner.findIndex(calls('core::num::from_be_bytes'));
  assert(decode > 0);
  assert.match(code, / = \$readBE\(v\d+\)/);
  assert.match(code, /^[ \t]+\$drainBE\(v\d+\);/m);
  // Change the successful branch to exit early. The optimized loop must
  // disappear and the new control flow must affect the actual digest.
  const branches = inner.find(s => s.kind.Switch).kind.Switch.branches;
  branches[1].statements.push(structuredClone(branches[0].statements[0]));
  const earlyPath = emit('early');
  branches[1].statements.pop();
  assert.doesNotMatch(readFileSync(earlyPath, 'utf8'), /^[ \t]+\$drainBE\(/m);
  const early = await import(pathToFileURL(earlyPath));
  // Without the immediate lifetime end we must keep ordinary array copies.
  const [end] = inner.splice(decode + 1, 1);
  assert.equal(end.kind.StorageDead, inner[decode].kind.Call.call.args[0].Move.kind.Local);
  const copyFile = emit('copy');
  inner.splice(decode + 1, 0, end);
  const copy = readFileSync(copyFile, 'utf8');
  assert.match(copy, / = \$tryArray\(v\d+, 4\)/);
  assert.doesNotMatch(copy, / = \$readBE\(/);
  const fallback = await import(pathToFileURL(copyFile));
  const current = await import(pathToFileURL(entry));
  const message = Uint8Array.from({length: 129}, (_, i) => 255-i);
  assert.notDeepEqual(early.sha256(message), current.sha256(message));
  assert.deepEqual(fallback.sha256(message), current.sha256(message));
  const chunks = outer.statements.find(calls('core::slice::chunks_exact')).kind.Call;
  const size = chunks.call.args[1].Const.Untagged.kind.Integer.Unsigned;
  assert.deepEqual(size, ['Usize', '4']);
  size[1] = '3';
  const short = await import(pathToFileURL(emit('short')));
  assert.throws(() => short.sha256(message), /Rust panic/);
  size[1] = '4';

  const delegate = body('sha2::sha256::compress256');
  const original = delegate.body;
  delegate.body = 'Opaque';
  emit('opaque', /compress256: missing structured LLBC body/);
  delegate.body = original;

  const pad = body('block_buffer::len64_padding_be').body.Structured.body;
  const call = pad.statements.map(s => s.kind.Call?.call)
    .find(c => c?.func.Regular.kind.Fun === body('block_buffer::digest_pad').def_id);
  const delim = call.args[1].Const.Untagged.kind.Integer.Unsigned;
  assert.deepEqual(delim, ['U8', '128']);
  delim[1] = '129';
  const changed = await import(pathToFileURL(emit('changed')));
  const originalModule = await import(pathToFileURL(entry));
  const abc = Uint8Array.of(97,98,99);
  assert.notDeepEqual(changed.sha256(abc), originalModule.sha256(abc));
  console.log('Exact LLBC re-emission, missing body and padding mutation passed');
} finally {
  rmSync(dir, { recursive: true, force: true });
}

// Exercise the private iterators in the exact emitted module. Keep these
// probes outside the exported Rust API and the measured artifact.
const probe = code + '\nexport { $mut, $chunks, $zip, $next, $readBE, $tryArray, $drainBE, $each, $enumerate, $be };';
const { $mut, $chunks, $zip, $next, $readBE, $tryArray, $drainBE, $each, $enumerate, $be } = await import(
  'data:text/javascript;base64,' + Buffer.from(probe).toString('base64')
);
const words = [1, 2, 3];
const bytes = Uint8Array.of(1, 2, 3, 4, 5);
const pairs = $zip($mut(words), $chunks(bytes, 2));
const [first, a] = $next(pairs)[0];
const [second, b] = $next(pairs)[0];
assert.equal($next(pairs).tag, 0);
assert.equal($next(pairs).tag, 0);
second.value = 7;
first.value = 9;
assert.deepEqual(words, [9, 7, 3]);
a[0] = 8;
b[1] = 6;
assert.deepEqual([...bytes], [8, 2, 3, 6, 5]);
assert.throws(() => $chunks(bytes, 0), /Rust panic/);
const right = words.values();
assert.equal($next($zip($chunks(bytes, 6), right)).tag, 0);
assert.equal(right.next().value, 9);
console.log('Iterator locations, views, exhaustion and panic passed');

const window = Uint8Array.of(0, 0x80, 1, 2, 0xff, 0).subarray(1, 5);
assert.equal($readBE(window), 0x800102ff);
for (const n of [0, 3, 5]) assert.throws(() => $readBE(new Uint8Array(n)), /Rust panic/);
const owned = $tryArray(window, 4)[0];
window.fill(0);
assert.equal($readBE(owned), 0x800102ff);
console.log('Checked big-endian reads and owned fallback passed');

// Compare the original iterator loop to the fast path at every short
// boundary, including partially consumed inputs and the final failed next.
function consume(length, count, skip, optimize) {
  const dest = Array(count).fill(91);
  const src = Uint8Array.from({ length: length+3 }, (_, i) => i*71).subarray(3);
  const slots = $mut(dest);
  const chunks = $chunks(src, 4);
  if (skip & 1) slots.next();
  if (skip & 2) chunks.next();
  const it = $zip(slots, chunks);
  if (optimize) $drainBE(it);
  for (;;) {
    const item = $next(it);
    if (item.tag === 0) break;
    const [slot, bytes] = item[0];
    slot.value = $readBE(bytes);
    assert(!optimize, 'missed a complete pair');
  }
  assert.equal($next(it).tag, 0);
  return { dest, left: slots.i, right: chunks.i };
}
for (let length = 0; length <= 20; ++length) {
  for (let count = 0; count <= 6; ++count) {
    for (let skip = 0; skip < 4; ++skip) {
      const slow = consume(length, count, skip, false);
      const fast = consume(length, count, skip, true);
      assert.deepEqual(fast.dest, slow.dest);
      assert.equal(fast.left, slow.left);
      assert.equal(fast.right, slow.right);
    }
  }
}
const unrelated = $zip([1].values(), [2].values());
$drainBE(unrelated);
assert.deepEqual($next(unrelated)[0], [1,2]);
console.log('588 zip boundary and cursor comparisons passed');

// Enumerate starts at zero even when its source has already advanced.
// for_each resumes the enumeration and must hand out distinct locations.
const values = [1, 2, 3, 4];
const slots = $mut(values);
slots.next();
const enumerated = $enumerate(slots);
const [index, retained] = enumerated.next().value;
assert.equal(index, 0);
const seen = [];
function record(state, [pair]) { state.push(pair); }
assert.deepEqual($each(enumerated, seen, record), []);
assert.deepEqual(seen.map(([i]) => i), [1, 2]);
seen[1][1].value = 42;
seen[0][1].value = 41;
retained.value = 40;
assert.deepEqual(values, [1, 40, 41, 42]);
assert.equal(slots.next().done, true);
assert.equal(enumerated.next().done, true);
$each(enumerated, seen, record);
assert.equal(seen.length, 2);
const nested = [];
$each($enumerate($enumerate([5, 6].values())), nested, record);
assert.deepEqual(nested, [[0, [0, 5]], [1, [1, 6]]]);
console.log('Partial enumeration, retained slots and generic fallback passed');

const reference = new DataView(new ArrayBuffer(4));
function checkWord(x) {
  reference.setUint32(0, x);
  const result = $be(x, 4);
  assert.deepEqual(result, new Uint8Array(reference.buffer));
  assert.equal($readBE(result), x);
}
for (const x of [0, 1, 0x7fffffff, 0x80000000, 0x89abcdef, 0xffffffff]) checkWord(x);
for (let shift = 0; shift < 32; shift += 8) {
  for (let byte = 0; byte < 256; ++byte) checkWord((byte << shift) >>> 0);
}
const firstWord = $be(0xffffffff, 4);
const nextWord = $be(0xffffffff, 4);
firstWord.fill(0);
assert.equal($readBE(nextWord), 0xffffffff);
assert.deepEqual([...$be(0x80010203040506ffn, 8)], [128,1,2,3,4,5,6,255]);
console.log('Big-endian byte writes and output ownership passed');
