// Run after the serial record certificate, mutations and native checks.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {existsSync, readFileSync, renameSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {isMainThread} from 'node:worker_threads';
import {runIndependentGroups} from './aeneas_parallel.mjs';

const [stage, root, bundle] = process.argv.slice(2);
const out = join(root, 'target/browser-fixtures/aeneas-records');
const bin = join(root, 'target/emitter/debug');
const compact = join(root, 'target/compact-scanner/debug/scalar-unit-emit');
const suite = (key, script, ...flags) =>
  [key, [join(root, 'tools/aeneas_' + script + '.mjs'), bundle, bin, join(out, key), ...flags]];
const integrated = (key, script, ...flags) =>
  [key, [join(root, 'tools/aeneas_' + script + '.mjs'), stage, bundle, bin, compact, join(out, key), ...flags]];

const suites = [
  suite('products', 'live_products'),
  suite('updates', 'record_updates'),
  suite('signed-updates', 'record_updates', '--signed-stores'),
  suite('text-updates', 'record_updates', '--text-stores'),
  suite('pairs', 'pair_updates', join(out, 'scalar.mjs')),
  suite('choices', 'option_values'),
  integrated('presence', 'text_presence'),
  integrated('static-text', 'static_text'),
  integrated('fresh-records', 'fresh_records'),
  integrated('guarded-rem', 'guarded_rem'),
  integrated('checked-rem', 'guarded_rem', '--checked-method'),
  suite('fields', 'option_fields'),
  suite('results', 'option_results'),
  ...['result_inputs', 'returned_results', 'signed_results', 'result_records', 'text_result_flow', 'unit_results']
    .map(key => suite(key, 'option_results', key)),
];
const keys = suites.map(([key]) => key);
const commands = new Map(suites);

function run(key) {
  assert(!existsSync(join(out, key)), key + ': stale record fixture');
  execFileSync('node', commands.get(key), {
    cwd: root, stdio: 'inherit',
    env: {...process.env, LEAN_NUM_THREADS: '1', VETCH_LEAN_BUILD_WORKERS: '1', VETCH_AENEAS_FIXTURE_WORKERS: '1'},
  });
  const report = JSON.parse(readFileSync(join(out, key, 'report.json'), 'utf8'));
  // The two older final-only receipts record native comparisons directly.
  if (key === 'products') assert.equal(report.rows, 16);
  else if (key === 'choices') {
    assert.equal(report.groups.signed.native, 20);
    assert.equal(report.groups.text.native, 48);
  }
  if (!['products', 'choices'].includes(key) || Object.hasOwn(report, 'complete'))
    assert.equal(report.complete, true, key + ': incomplete record fixture');
}

// Only the parent updates progress. Keep earlier receipts on interrupted runs,
// including any peer that finished while another worker was failing.
const ledger = join(out, 'suite-report.json');
const progress = {complete: false, suites: Object.fromEntries(keys.map(key => [key, {status: 'queued'}]))};
function save() {
  writeFileSync(ledger + '.tmp', JSON.stringify(progress, null, 2) + '\n');
  renameSync(ledger + '.tmp', ledger);
}
try {
  await runIndependentGroups({
    entry: import.meta.url, keys, run,
    onStart(key, completed) {
      progress.suites[key] = {status: 'started'};
      save();
      console.log('[validation] starting record', key, completed + '/' + keys.length, 'complete');
    },
    onFinish(key, _, completed, seconds) {
      progress.suites[key] = {status: 'passed', seconds};
      save();
      console.log('[validation] passed record', key, completed + '/' + keys.length, seconds.toFixed(1) + 's');
    },
  });
  progress.complete = true;
} finally {
  if (isMainThread) {
    for (const row of Object.values(progress.suites)) if (row.status === 'started') row.status = 'failed';
    save();
  }
}
