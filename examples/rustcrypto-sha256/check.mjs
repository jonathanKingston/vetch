import { llbcDecls, llbcPath } from '../../tools/llbc.mjs';
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { pathToFileURL } from 'node:url';

const url = pathToFileURL(process.argv[2]);
const llbc = JSON.parse(readFileSync(new URL(url.href.replace(/\.mjs$/, '.llbc'))));
const functions = llbcDecls(llbc.translated.fun_decls).filter(f => f?.body?.Structured);
for (const method of ['compress', 'sha256_digest_block_u32', 'sha256_digest_round_x2', 'schedule']) {
  const path = 'sha2::sha256::soft::' + method;
  assert(functions.some(f => !f.item_meta.is_local &&
    llbcPath(f.item_meta.name).map(p => p.Ident?.[0]).join('::') === path), path);
}
const cases = execFileSync('cargo', ['run', '--quiet', '--locked', '--example', 'oracle'], {
  cwd: new URL('.', import.meta.url), encoding: 'utf8',
}).trim().split('\n').map(JSON.parse);
globalThis.fetch = globalThis.WebAssembly = undefined;
const mod = await import(url);
assert.deepEqual(Object.keys(mod), ['compress']);
const { compress } = mod;
for (const [initial, blocks, expected] of cases) {
  const before = structuredClone(blocks);
  const state = initial.slice();
  assert.equal(compress(state, blocks), undefined);
  assert.deepEqual(state, expected);
  assert.deepEqual(blocks, before);
  const typed = Uint32Array.from(initial);
  for (const block of blocks) compress(typed, [Uint8Array.from(block)]);
  assert.deepEqual([...typed], expected);
}
const initial = [0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
const abc = new Uint8Array(64);
abc.set([97, 98, 99, 128]);
abc[63] = 24;
const result = initial.slice();
compress(result, [abc]);
assert.equal(result.map(x => x.toString(16).padStart(8, '0')).join(''),
  'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
for (const invalid of [[], Array(8), new Uint8Array(8), Object.freeze([...initial]),
  ...[-1, 1.2, 2**32, NaN].map(x => initial.with(0, x))]) {
  assert.throws(() => compress(invalid, [abc]), TypeError);
}
for (const bad of [new Uint8Array(63), new Uint8Array(65), new Uint32Array(64),
  Array(64), [...abc].with(0, 256), [...abc].with(0, -1)]) {
  const state = [...initial];
  assert.throws(() => compress(state, [abc, bad]), TypeError);
  assert.deepEqual(state, initial);
}
const memory = new ArrayBuffer(96);
assert.throws(() => compress(new Uint32Array(memory, 0, 8), [new Uint8Array(memory, 16, 64)]), TypeError);
compress(new Uint32Array(memory, 0, 8), [new Uint8Array(memory, 32, 64)]);
console.log('RustCrypto LLBC compressor matches NIST and', cases.length, 'native cases');
