// One fresh build supplies the staged Lean libraries, pinned bundle and emitters.
// Each command owns a different browser fixture. No earlier receipt is an input.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {appendFileSync, lstatSync, mkdirSync, readFileSync} from 'node:fs';
import {basename, dirname, join} from 'node:path';
import {isMainThread} from 'node:worker_threads';
import {runIndependentGroups} from './aeneas_parallel.mjs';

const [stage, root, bundle, ...args] = process.argv.slice(2);
const tools = join(root, 'tools');
const fixtures = join(root, 'target/browser-fixtures');
const bin = join(root, 'target/emitter/debug');
const compact = join(root, 'target/compact-scanner/debug/scalar-unit-emit');
const log = process.env.VETCH_EXPECTED_REJECTIONS_LOG;
const group = args[0] === '--' ? 'functional' : args.shift();
const sizes = new Map([['functional', 28], ['generics', 3], ['methods', 3], ['payload', 8], ['edits', 7]]);
assert(sizes.has(group), 'unknown fixture group');
const logs = join(stage, group + '-rejections');
const stat = path => lstatSync(path, {throwIfNoEntry: false});

// Keep the argument arrays in build.sh beside the other fixture commands.
// Parse the whole list, including output ownership, before launching any child.
const rows = [];
for (const arg of args) {
  if (arg === '--') rows.push([]);
  else {
    assert(rows.length, 'expected a fixture command delimiter');
    rows.at(-1).push(arg);
  }
}
const commands = new Map();
for (const row of rows) {
  assert(row.length >= 5, 'incomplete fixture command');
  const [script, source, extractor, emitter, first, second] = row;
  assert.equal(dirname(script), tools);
  assert.match(basename(script), /^aeneas_[a-z0-9_]+\.mjs$/);
  assert.deepEqual([source, extractor, emitter], [stage, bundle, bin]);
  const out = first === compact ? second : first;
  for (const flag of row.slice(first === compact ? 6 : 5))
    assert(flag === join(stage, 'dist/scalar.mjs') || /^--[a-z0-9-]+$/.test(flag), 'unexpected fixture input');
  assert.equal(dirname(out), fixtures);
  const key = basename(out);
  assert.match(key, /^aeneas-[a-z0-9-]+$/);
  assert.equal(out, join(fixtures, key));
  assert(!commands.has(key), key + ': duplicate fixture');
  if (isMainThread) assert(!stat(out), key + ': stale fixture');
  commands.set(key, row);
}
assert.equal(commands.size, sizes.get(group), 'incomplete ' + group + ' fixture batch');

function run(key) {
  const out = join(fixtures, key);
  const env = {...process.env};
  if (log) env.VETCH_EXPECTED_REJECTIONS_LOG = join(logs, key);
  execFileSync('python3', [join(tools, 'validation_timing.py'), '--', 'node', ...commands.get(key)],
    {env, stdio: 'inherit'});
  const report = join(out, 'report.json');
  assert(stat(out)?.isDirectory() && stat(report)?.isFile(), key + ': missing fresh report');
  const receipt = JSON.parse(readFileSync(report, 'utf8'));
  assert.equal(receipt.complete, true, key + ': incomplete fixture');
  assert(Array.isArray(receipt.commands) && receipt.commands.length, key + ': empty command log');
}

const keys = [...commands.keys()];
if (isMainThread && log) mkdirSync(logs);
// Only the parent appends to the CI log. Publish each completed prefix
// promptly, then drain any partial diagnostics when both workers stop.
const finished = new Set();
let nextLog = 0;
function flush(drain = false) {
  while (log && nextLog < keys.length && (drain || finished.has(keys[nextLog]))) {
    const file = join(logs, keys[nextLog++]);
    if (stat(file)) appendFileSync(log, readFileSync(file));
  }
}
const start = performance.now();
let status = 'failed';
try {
  await runIndependentGroups({
    entry: import.meta.url, keys, run,
    onFinish(key) {
      finished.add(key);
      flush();
    },
  });
  status = 'passed';
} finally {
  if (isMainThread) {
    flush(true);
    const seconds = (performance.now() - start) / 1000;
    const name = group + ' fixtures';
    const profile = process.env.VALIDATION_PROFILE_JSONL;
    if (profile) appendFileSync(profile, JSON.stringify({schema: 1, pid: process.pid, name, seconds, status}) + '\n');
    console.log('[validation] ' + status + ' ' + name + ': ' + seconds.toFixed(3) + 's');
  }
}
