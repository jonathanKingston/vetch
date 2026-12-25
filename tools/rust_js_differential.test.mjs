// Toolchain-free checks of the random crate generator in rust_js_differential.mjs.
// The comparison itself needs rustc, Charon and the emitter, and runs in verify.py.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { test } from 'node:test';

const tool = new URL('./rust_js_differential.mjs', import.meta.url).pathname;

function generate(seed, ...extra) {
  const dir = mkdtempSync(join(tmpdir(), 'rjd-test-'));
  const r = spawnSync(process.execPath, [tool, '--only-generate', dir, '--seed', String(seed), ...extra], { encoding: 'utf8' });
  assert.equal(r.status, 0, r.stderr);
  const files = Object.fromEntries(['src/lib.rs', 'native.rs', 'cases.json', 'bindings.json']
    .map(f => [f, readFileSync(join(dir, f), 'utf8')]));
  rmSync(dir, { recursive: true, force: true });
  return files;
}

test('generation is deterministic and free of reduction markers', () => {
  const a = generate(7), b = generate(7), c = generate(8);
  assert.deepEqual(a, b);
  assert.notEqual(a['src/lib.rs'], c['src/lib.rs']);
  for (const text of Object.values(a)) assert.doesNotMatch(text, /[\u0001\u0002]/);
});

test('every export has bindings and cases, and the native driver calls each case', () => {
  const files = generate(3);
  const exports = [...files['src/lib.rs'].matchAll(/pub fn (\w+)/g)].map(m => m[1]);
  assert.ok(exports.length > 0);
  assert.deepEqual(Object.keys(JSON.parse(files['bindings.json']).exports).sort(), [...exports].sort());
  const { cases } = JSON.parse(files['cases.json']);
  assert.deepEqual([...new Set(cases.map(c => c.fn))].sort(), [...exports].sort());
  assert.equal(files['native.rs'].match(/show\(\|\| /g).length, cases.length);
});

test('--types and --without narrow the generated subset', () => {
  const lib = generate(11, '--types', 'u32,bool', '--without', 'generic,generic-closure,closure,closure-mut,option-closure,enum,record,result')['src/lib.rs'];
  assert.doesNotMatch(lib, /\b(i32|u64|f64|u8)\b|fn pick|fn twice|enum Shape|struct Acc|\|\w+: \w+\|/);
});
