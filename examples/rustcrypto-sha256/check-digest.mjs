import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { createRequire } from 'node:module';
import { basename } from 'node:path';
import { pathToFileURL } from 'node:url';

const entry = pathToFileURL(process.argv[2]);
const sibling = suffix => new URL(entry.href.replace(/\.mjs$/, suffix));
const code = readFileSync(entry, 'utf8');
const hybrid = process.argv.includes('--hybrid');
const kernelName = basename(sibling('.blocks.mjs').pathname);
if (hybrid) {
  const { lower } = await import('../../tools/byte_wrapper.mjs');
  const config = JSON.parse(readFileSync(new URL('hybrid.json', import.meta.url)));
  const llbc = JSON.parse(readFileSync(sibling('.blocks.llbc')));
  const ir = readFileSync(sibling('.ll'), 'utf8');
  const { code: expectedCode, types } = lower(ir, config, kernelName, llbc);
  assert.equal(code, expectedCode);
  assert.equal(types, readFileSync(sibling('.d.mts'), 'utf8'));
  assert.throws(() => lower(ir.replace('compress256(', 'wrongTarget('), config, kernelName, llbc), /unsupported call/);
  assert.throws(() => lower(ir.replace(' = alloca ', ' = mystery '), config, kernelName, llbc), /unsupported wrapper/);
  assert.throws(() => lower(ir.replace('sret(', 'unknown('), config, kernelName, llbc), /fixed byte result/);

  for (const layout of [{state_words: 4}, {block_bytes: 32}]) {
    const wrong = { ...config, byte_wrapper: { ...config.byte_wrapper, ...layout } };
    assert.throws(() => lower(ir, wrong, kernelName, llbc), /kernel does not match/);
  }
} else {
  assert.doesNotMatch(code, /\b(?:import|WebAssembly|fetch|crypto)\b/);
  assert.equal(readFileSync(sibling('.d.mts'), 'utf8'),
    'export function sha256(message: Uint8Array): Uint8Array;\n');
}

// Execute identical tests in Node and Chromium. Include a nonzero input
// byteOffset, repeat calls on the same message and check for caller mutation.
async function exercise({ url, cases }) {
  globalThis.WebAssembly = globalThis.fetch = undefined;
  const { sha256 } = await import(url);
  for (const [n, expected] of cases) {
    const msg = new Uint8Array(n + 7).subarray(3, n + 3);
    for (let i = 0; i < n; i++) msg[i] = n === 1_000_000 ? 97 : (i * 73 + n) & 255;
    const before = msg.slice();
    const out = sha256(msg);
    if (!(out instanceof Uint8Array) || out.length !== 32) throw Error('invalid result');
    const actual = Array.from(out, x => x.toString(16).padStart(2, '0')).join('');
    if (expected !== actual) throw Error('digest mismatch for length ' + n);
    if (msg.some((b, i) => b !== before[i])) throw Error('input was mutated');
  }
  const message = new Uint8Array([97, 98, 99]);
  const first = sha256(message);
  first.fill(0);
  const second = sha256(message);
  if (first[0] || second[0] !== 0xba) throw Error('output alias');
  return cases.length;
}
const lengths = [...Array(261).keys(), 511, 512, 513, 1024, 4097, 65536, 1_000_000];
const cases = lengths.map(n => {
  const msg = Buffer.alloc(n, 97);
  if (n !== 1_000_000) for (let i = 0; i < n; i++) msg[i] = (i * 73 + n) & 255;
  return [n, createHash('sha256').update(msg).digest('hex')];
});
assert.equal(cases.at(-1)[1], 'cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0');
const saved = { WebAssembly, fetch };
try {
  console.log('Node digests', await exercise({url: entry.href, cases}));
  const { sha256 } = await import(entry);
  assert.throws(() => sha256([]), TypeError);
  assert.throws(() => sha256(new Uint32Array(3)), TypeError);
  assert.equal(Buffer.from(sha256(Buffer.from('abc'))).toString('hex'),
    'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
} finally {
  Object.assign(globalThis, saved);
}

if (process.argv.includes('--browser')) {
  const { chromium } = createRequire(import.meta.url)('playwright');
  const browser = await chromium.launch();
  try {
    const page = await browser.newPage({serviceWorkers: 'block'});
    const files = new Map([['/entry.mjs', code]]);
    if (hybrid) files.set('/' + kernelName, readFileSync(sibling('.blocks.mjs'), 'utf8'));
    const origin = 'https://fixture.invalid';
    const rejected = [];
    await page.route('**/*', route => {
      const url = new URL(route.request().url());
      if (url.origin === origin && url.pathname === '/')
        return route.fulfill({contentType:'text/html', body:'<!doctype html>'});
      if (url.origin === origin && files.has(url.pathname))
        return route.fulfill({contentType:'text/javascript', body:files.get(url.pathname)});
      rejected.push(url.href);
      return route.abort();
    });
    await page.goto(origin);
    console.log('Chromium', browser.version(), 'digests',
      await page.evaluate(exercise, {url: origin + '/entry.mjs', cases}));
    assert.deepEqual(rejected, []);
  } finally {
    await browser.close();
  }
}
