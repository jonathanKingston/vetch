// Offline checks for the small SJCL compatibility surface.
import assert from 'node:assert/strict';
import { createHmac } from 'node:crypto';
import { buildSync } from 'esbuild';
import { chromium } from 'playwright';
import { sjcl } from './adapters/sjcl-compat.mjs';

const keys = ['', 'sample', 'é and 雪', ...[63, 64, 65, 131].map(n => 'k'.repeat(n))];
const strings = ['', 'abc', 'e\u0301', 'snow 雪', 'emoji 🍀', ...[55, 56, 63, 64, 65, 131].map(n => 'm'.repeat(n))];
const expected = keys.flatMap(key => strings.map(message =>
  [key, message, createHmac('sha256', key).update(message).digest('hex')]));
const legacy = [
  [0, '645fc9b76d76fb5277d3daae3748a85f3f805657625cd44ef1e09e8ce11f5bc3'],
  [-42, '4f803a25ba0276f8a94a7f3b50a9259eca66c4520c5e15eb946bcf63e10a94dd'],
  [0.03125, '645fc9b76d76fb5277d3daae3748a85f3f805657625cd44ef1e09e8ce11f5bc3'],
  [2 ** 40, '695f4773ceabab941d8b34a831ae9b108ec7eb7216e95c7add53972cff83c5d9'],
];

// Numeric goldens use SJCL 1.0.9 behavior, not Node's byte HMAC.
function run(s, cases, numbers) {
  const eq = (a, b) => { if (a !== b) throw Error('Mismatch: ' + a + ' != ' + b); };
  const { codec, hash, misc } = s;
  for (const [key, message, expected] of cases) {
    const hmac = new misc.hmac(codec.utf8String.toBits(key), hash.sha256);
    eq(codec.hex.fromBits(hmac.encrypt(message)), expected);
    eq(codec.hex.fromBits(hmac.mac(codec.utf8String.toBits(message))), expected);
  }
  const hmac = new misc.hmac(codec.utf8String.toBits('sample'), hash.sha256);
  for (const [number, expected] of numbers) eq(codec.hex.fromBits(hmac.encrypt(number)), expected);
  for (const value of ['\ud800', '\udc00']) {
    try { codec.utf8String.toBits(value); throw Error('Malformed string accepted'); }
    catch (e) { if (!(e instanceof URIError)) throw e; }
  }
  try { hmac.encrypt(Infinity); throw Error('Non-finite checksum accepted'); }
  catch (e) { if (!(e instanceof RangeError)) throw e; }
  eq(codec.hex.fromBits(hash.sha256.hash('abc')), 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad');
  return cases.length * 2 + numbers.length + 4;
}

const local = run(sjcl, expected, legacy);
const bundled = buildSync({
  entryPoints: ['adapters/sjcl-compat.mjs'], format: 'esm', bundle: true,
  minify: true, write: false, target: 'es2022',
}).outputFiles[0].contents;
const moduleUrl = 'data:text/javascript;base64,' + Buffer.from(bundled).toString('base64');
const browser = await chromium.launch();
try {
  const page = await browser.newPage({ serviceWorkers: 'block' });
  await page.route('**/*', route => route.abort());
  // The test function has no imports free in its scope.
  const checked = await page.evaluate(async ({ url, cases, numerics, body }) => {
    const { sjcl } = await import(url);
    const run = (0, eval)('(' + body + ')');
    return run(sjcl, cases, numerics);
  }, { url: moduleUrl, cases: expected, numerics: legacy, body: run.toString() });
  assert.equal(checked, local);
  console.log(local, 'compatibility assertions each in Node and Chromium (offline)');
} finally {
  await browser.close();
}
