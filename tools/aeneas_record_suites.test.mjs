import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';
import {fileURLToPath} from 'node:url';

const scripts = {
  live_products: ['products'],
  record_updates: ['updates', 'signed-updates', 'text-updates'],
  pair_updates: ['pairs'], option_values: ['choices'], text_presence: ['presence'],
  static_text: ['static-text'], fresh_records: ['fresh-records'], guarded_rem: ['guarded-rem', 'checked-rem'],
  option_fields: ['fields'],
  option_results: ['results', 'result_inputs', 'returned_results', 'signed_results', 'result_records',
    'text_result_flow', 'unit_results'],
};
const stub = `
import assert from 'node:assert/strict';
import {existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {basename, join, sep} from 'node:path';
const {OUT, FAULT, WAIT_FOR_PEER} = process.env;
const args = process.argv.slice(1);
const dir = args.find(path => path.startsWith(OUT + sep));
const key = basename(dir);
for (const name of ['LEAN_NUM_THREADS', 'VETCH_LEAN_BUILD_WORKERS', 'VETCH_AENEAS_FIXTURE_WORKERS'])
  assert.equal(process.env[name], '1');
assert.equal(readFileSync(join(OUT, 'scalar.mjs'), 'utf8'), 'verified');
mkdirSync(dir);
console.log('running ' + key);
if (WAIT_FOR_PEER && ['products', 'updates'].includes(key)) {
  const other = join(OUT, key === 'products' ? 'updates' : 'products');
  const limit = Date.now() + 5000;
  while (!existsSync(other)) {
    assert(Date.now() < limit, 'parallel peer never started');
    Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 5);
  }
}
const receipt = key === 'products' ? {rows: 16}
  : key === 'choices' ? {groups: {signed: {native: 20}, text: {native: 48}}}
  : {complete: !(FAULT === 'incomplete' && key === 'updates')};
if (!(FAULT === 'missing' && key === 'products'))
  writeFileSync(join(dir, 'report.json'), JSON.stringify({args, ...receipt}));
if (FAULT === 'exit' && key === 'products') {
  console.error('failed product check');
  process.exitCode = 7;
}
`;

function exercise(t, workers, fault = '') {
  const root = mkdtempSync(join(tmpdir(), 'record suites '));
  t.after(() => rmSync(root, {recursive: true, force: true}));
  const out = join(root, 'target/browser-fixtures/aeneas-records');
  mkdirSync(out, {recursive: true});
  writeFileSync(join(out, 'scalar.mjs'), 'verified');
  mkdirSync(join(root, 'tools'));
  for (const name of Object.keys(scripts)) writeFileSync(join(root, 'tools/aeneas_' + name + '.mjs'), stub);
  const script = fileURLToPath(new URL('./aeneas_record_suites.mjs', import.meta.url));
  const result = spawnSync(process.execPath, ['--import', 'data:text/javascript,process.availableMemory=()=>16*1024**3',
    script, 'stage', root, 'bundle'], {encoding: 'utf8', timeout: 30000,
    env: {...process.env, OUT: out, FAULT: fault, WAIT_FOR_PEER: workers === '2' ? 'yes' : '',
      VETCH_AENEAS_FIXTURE_WORKERS: workers, VETCH_LEAN_BUILD_WORKERS: '2', LEAN_NUM_THREADS: '2'}});
  assert.ifError(result.error);
  assert.equal(result.signal, null);
  const ledger = JSON.parse(readFileSync(join(out, 'suite-report.json'), 'utf8'));
  return {root, out, result, ledger};
}

for (const workers of ['1', '2']) {
  test('preserves all record commands and evidence with worker count ' + workers, t => {
    const {root, out, result, ledger} = exercise(t, workers);
    assert.equal(result.status, 0, result.stderr);
    assert.equal(ledger.complete, true);
    assert.deepEqual(Object.keys(ledger.suites), Object.values(scripts).flat());
    const bin = join(root, 'target/emitter/debug');
    const compact = join(root, 'target/compact-scanner/debug/scalar-unit-emit');
    const flags = {'signed-updates': '--signed-stores', 'text-updates': '--text-stores',
      'checked-rem': '--checked-method', pairs: join(out, 'scalar.mjs')};
    for (const [script, keys] of Object.entries(scripts)) for (const key of keys) {
      assert.equal(ledger.suites[key].status, 'passed');
      assert(ledger.suites[key].seconds >= 0);
      assert(result.stdout.includes('running ' + key));
      const args = ['presence', 'static-text', 'fresh-records', 'guarded-rem', 'checked-rem'].includes(key)
        ? ['stage', 'bundle', bin, compact] : ['bundle', bin];
      args.push(join(out, key));
      if (flags[key]) args.push(flags[key]);
      if (script === 'option_results' && key !== 'results') args.push(key);
      assert.deepEqual(JSON.parse(readFileSync(join(out, key, 'report.json'), 'utf8')).args,
        [join(root, 'tools/aeneas_' + script + '.mjs'), ...args]);
    }
  });
  test('propagates a failed record command despite a receipt with worker count ' + workers, t => {
    const {result, ledger} = exercise(t, workers, 'exit');
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, /failed product check/);
    assert.equal(ledger.complete, false);
    assert.equal(ledger.suites.products.status, 'failed');
    assert.equal(ledger.suites.updates.status, workers === '2' ? 'passed' : 'queued');
  });
}

for (const [workers, fault] of [['1', 'incomplete'], ['2', 'missing']]) {
  test('rejects a clean exit when the record receipt is ' + fault, t => {
    const {result, ledger} = exercise(t, workers, fault);
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, fault === 'missing' ? /ENOENT/ : /incomplete record fixture/);
    assert.equal(ledger.complete, false);
    assert.equal(ledger.suites[fault === 'missing' ? 'updates' : 'products'].status, 'passed');
    assert.equal(ledger.suites[fault === 'missing' ? 'products' : 'updates'].status, 'failed');
  });
}
