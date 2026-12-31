import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {copyFileSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, realpathSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {test} from 'node:test';

// Original build order. Keep each variant and the runtime's argument position.
const cases = `
promoted_choices promoted-choices scalar
field_arithmetic field-arithmetic scalar
field_paths field-paths scalar
consumed consumed
owned_projection owned-projection
vector_module vector-module
record_module record-module scalar
u8 u8 scalar
word_bits word-bits
word_bits negation --negate
copy_choices copy-choices scalar
signed_matches signed-matches scalar
signed_matches signed-classification scalar --unsigned-result
signed_operations signed-operations scalar
signed_operations signed-casts scalar --casts
guarded_rem selected-remainder --selected-i32
word_bits wrapping-neg --wrapping-neg
word_bits checked-neg --checked-neg
option_inputs option-inputs
option_inputs nested-options --nested
option_inputs option-arithmetic --arithmetic scalar
enum_results enum-results scalar
scalar_results direct-results scalar --direct
scalar_results scalar-results scalar
tagged_results tagged-results scalar
word_outputs word-outputs scalar
word_outputs pick-outputs scalar --pick
tagged_reads tagged-reads scalar
tagged_reads direct-reads scalar --pick
tagged_reads mapped-reads scalar --map
tagged_reads paired-reads scalar --pairs
`.trim().split('\n').map(line => line.split(' '));
const keys = cases.map(([, key]) => 'aeneas-' + key);
// The first three commands stay serial. Both field checks run 8192 MiB kernels.
const batch = keys.slice(3);
const stub = `
import assert from 'node:assert/strict';
import {appendFileSync, existsSync, mkdirSync, readFileSync, writeFileSync} from 'node:fs';
import {basename, join, sep} from 'node:path';
const {OUT, FAULT, PAIR, VETCH_EXPECTED_REJECTIONS_LOG: log} = process.env;
const args = process.argv.slice(1);
const dir = args.find(path => path.startsWith(OUT + sep));
const key = basename(dir);
const first = key === 'aeneas-consumed';
const second = key === 'aeneas-owned-projection';
const prefix = ['aeneas-promoted-choices', 'aeneas-field-arithmetic', 'aeneas-field-paths'];
const serial = prefix.includes(key);
if (!FAULT) {
  const earlier = serial ? prefix.slice(0, prefix.indexOf(key)) : prefix;
  for (const prior of earlier) assert(existsSync(join(OUT, prior, 'report.json')), 'serial field proof unfinished');
}
mkdirSync(dir);
if (PAIR && !serial) {
  for (const name of ['LEAN_NUM_THREADS', 'VETCH_LEAN_BUILD_WORKERS', 'VETCH_AENEAS_FIXTURE_WORKERS'])
    assert.equal(process.env[name], '1');
  if (first || second) {
    const peer = join(OUT, first ? 'aeneas-owned-projection' : 'aeneas-consumed');
    const until = Date.now() + 10000;
    while (!existsSync(peer)) {
      assert(Date.now() < until, 'parallel peer never started');
      Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 10);
    }
  }
} else if (!first && !serial) {
  assert(existsSync(join(OUT, 'aeneas-consumed/report.json')));
  if (log) assert(readFileSync(process.env.REJECTIONS, 'utf8').includes('aeneas-consumed'));
}
if (log) {
  assert.equal(basename(log), serial ? 'rejections.log' : key);
  appendFileSync(log, key + '\\n');
}
const fault = first && FAULT;
if (fault !== 'missing') writeFileSync(join(dir, 'report.json'),
  JSON.stringify({args, cwd: process.cwd(), commands: fault === 'empty' ? [] : [key], complete: fault !== 'partial'}));
if (fault === 'exit') {
  console.error('failed fixture despite a receipt');
  process.exitCode = 7;
}
`;

function exercise(t, {pair = false, fault = '', edit = text => text, log = true} = {}) {
  const root = realpathSync(mkdtempSync(join(tmpdir(), 'functional suites ')));
  t.after(() => rmSync(root, {recursive: true, force: true}));
  const stage = join(root, 'stage'), bundle = join(root, 'bundle'), tools = join(root, 'tools');
  const out = join(root, 'target/browser-fixtures'), profile = join(stage, 'times.jsonl');
  const cwd = join(bundle, 'backends/lean'), rejections = join(stage, 'rejections.log');
  for (const dir of [stage, tools, out, cwd]) mkdirSync(dir, {recursive: true});
  for (const name of ['aeneas_functional_suites.mjs', 'aeneas_parallel.mjs', 'validation_timing.py'])
    copyFileSync(new URL('./' + name, import.meta.url), join(tools, name));
  for (const [script] of cases) writeFileSync(join(tools, 'aeneas_' + script + '.mjs'), stub);
  if (fault === 'stale') mkdirSync(join(out, keys.at(-1)));
  if (log) writeFileSync(rejections, 'previous\n');
  // Exercise the real Bash argument expansion and timing wrapper. Only stub
  // the expensive fixture processes and memory budget in this sandbox.
  const build = readFileSync(new URL('./build.sh', import.meta.url), 'utf8');
  const begin = build.indexOf(fault ? 'node "$2/tools/aeneas_functional_suites.mjs"'
    : 'check node "$2/tools/aeneas_promoted_choices.mjs"');
  const end = build.indexOf('check node "$2/tools/aeneas_copy_projections.mjs"');
  assert(begin > 0 && end > begin, 'functional suite block missing');
  const command = 'validation_app=$2\n' + build.match(/check\(\) \{ python3 .*?\}/)[0] + '\n' + edit(build.slice(begin, end));
  const result = spawnSync('bash', ['-euc', 'node() { command node --import "data:text/javascript,process.availableMemory=()=>16*1024**3" "$@"; }\n' +
    command, '_', stage, root, bundle], {cwd, encoding: 'utf8', timeout: 60000,
    env: {...process.env, OUT: out, REJECTIONS: rejections, FAULT: fault, PAIR: pair ? 'yes' : '', VALIDATION_PROFILE_JSONL: profile,
      VETCH_EXPECTED_REJECTIONS_LOG: log ? rejections : '', VETCH_AENEAS_FIXTURE_WORKERS: pair ? '2' : '1',
      VETCH_LEAN_BUILD_WORKERS: '2', LEAN_NUM_THREADS: '2'}});
  assert.ifError(result.error);
  assert.equal(result.signal, null);
  const rows = existsSync(profile) ? readFileSync(profile, 'utf8').trim().split('\n').map(JSON.parse) : [];
  return {root, stage, bundle, cwd, tools, out, result, rows, rejections};
}

test('keeps both 8192 MiB combined field checks serial before the 4096 MiB groups', () => {
  const build = readFileSync(new URL('./build.sh', import.meta.url), 'utf8');
  const [serial, batch] = build.split('node "$2/tools/aeneas_functional_suites.mjs"');
  for (const name of ['field_arithmetic', 'field_paths']) {
    const command = '"$2/tools/aeneas_' + name + '.mjs"';
    assert(serial.includes('check node ' + command));
    assert(!batch.includes(command));
  }
});

for (const pair of [false, true]) {
  test('exact functional commands and ordered evidence with ' + (pair ? 'two workers' : 'one worker'), t => {
    const {root, stage, bundle, cwd, tools, out, result, rows, rejections} = exercise(t, {pair});
    assert.equal(result.status, 0, result.stderr);
    assert.deepEqual(readdirSync(out).sort(), keys.toSorted());
    assert.equal(readFileSync(rejections, 'utf8'), ['previous', ...keys, ''].join('\n'));
    assert.equal(rows.length, keys.length + 1);
    assert.equal(rows.at(-1).name, 'functional fixtures');
    assert(rows.every(row => row.schema === 1 && row.status === 'passed' && row.seconds >= 0));
    for (const [script, key, ...flags] of cases) {
      const dir = join(out, 'aeneas-' + key);
      const report = JSON.parse(readFileSync(join(dir, 'report.json'), 'utf8'));
      const args = [join(tools, 'aeneas_' + script + '.mjs'), stage, bundle, join(root, 'target/emitter/debug')];
      if (script === 'guarded_rem') args.push(join(root, 'target/compact-scanner/debug/scalar-unit-emit'));
      args.push(dir, ...flags.map(flag => flag === 'scalar' ? join(stage, 'dist/scalar.mjs') : flag));
      assert.deepEqual(report.args, args);
      assert.equal(report.cwd, cwd);
      assert.equal(rows.filter(row => row.name === 'command: node ' + args.join(' ')).length, 1);
    }
  });
}

for (const [fault, message] of [['missing', /missing fresh report/], ['partial', /incomplete fixture/],
  ['empty', /empty command log/], ['exit', /failed fixture despite a receipt/]]) {
  test('fails closed on ' + fault + ' and preserves completed diagnostics', t => {
    const pair = fault === 'exit';
    const {result, rows, rejections, out} = exercise(t, {pair, fault, log: pair});
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, message);
    assert.equal(rows.at(-1).status, 'failed');
    if (pair) {
      assert.equal(rows.find(row => row.name.includes('aeneas_consumed')).status, 'failed');
      assert(existsSync(join(out, batch[1], 'report.json')));
      assert(readFileSync(rejections, 'utf8').startsWith(['previous', ...batch.slice(0, 2), ''].join('\n')));
    } else assert.deepEqual(readdirSync(out), [batch[0]]);
  });
}

for (const [fault, from, to, message] of [
  ['stale', '', '', /stale fixture/],
  ['duplicate', batch[1], batch[0], /duplicate fixture/],
  ['bundle', '"$3" "$2/target/emitter', '"elsewhere" "$2/target/emitter', /deep-equal/],
  ['runtime', '$1/dist/scalar.mjs', '$2/dist/scalar.mjs', /unexpected fixture input/],
]) {
  test('rejects ' + fault + ' before starting any fixture', t => {
    const {result, rows, out} = exercise(t, {fault, edit: text => text.replace(from, to)});
    assert.notEqual(result.status, 0);
    assert.match(result.stderr, message);
    assert.deepEqual(rows, []);
    assert.deepEqual(readdirSync(out), fault === 'stale' ? [keys.at(-1)] : []);
  });
}
