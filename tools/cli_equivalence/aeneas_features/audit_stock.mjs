// Whole-source stock extraction inventory. Never load partial translations.
// This records where translation stopped, not emitter or kernel acceptance.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {copyFileSync, mkdirSync, readdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {stripVTControlCharacters} from 'node:util';
import {hash, load, read, run, save, success} from '../../cli_parity/checks.mjs';
import {requireLeanRejection} from '../../lean_rejection.mjs';

assert.equal(process.argv.length, 5, 'expected BUNDLE CLI_WORK NEW_DIRECTORY');
const [bundle, work, out] = process.argv.slice(2).map(path => resolve(path));
const src = join(work, 'inventory');
const translator = join(bundle, 'aeneas');
const version = 'aeneas nightly-2026.12.06-7d2dc39';
assert.equal(success(run(translator, ['-version']), 'Aeneas version').trim(), version);
const snapshot = load(join(src, 'report.json'));
assert.equal(snapshot.reference, '3769bd9cf01e5d05ab036a0cef144ded7c1ea92b');
assert.equal(snapshot.charon, hash(join(bundle, 'charon')));
const corpus = join(import.meta.dirname, '../inventory/audit.jsonl');
assert.equal(hash(corpus), '412ff9abcca53dc9326d3f1f89fb8502cc2993bb9e25e44c066883ce822786ff');
const rows = read(corpus).trim().split('\n').map(JSON.parse);
const history = load(join(src, 'audit.json'));
assert.equal(createHash('sha256').update(JSON.stringify(history)).digest('hex'),
  '5fdd645017d8692eee96a8395b4ecfd6cf60c76a1e915edda0e564a4bcbd6d11');

const failures = {
  loop_fixture: [
    'Breaks to outer loops are not supported yet',
    "Ignoring the body of 'loop_fixture::nested' because of previous error",
    '(Infinite) loops which do not contain breaks are not supported yet'
  ],
  signed_float: [
    'Improperly typed constant value', ...Array(8).fill('Invalid inputs for binop'),
    ...Array(2).fill('Invalid input for unop: wrap.- on f64'), ...Array(4).fill('Unreachable')
  ]
};
const borrow = 'alloc.string.String.as_str';
const from = 'alloc.string.String.Insts.CoreConvertFromShared0Str.from';
const externals = {
  llbc_bounded_vec_traversal_fixture: [borrow, from],
  llbc_conditional_vector_traversal_fixture: [borrow, from],
  llbc_indexed_removal_source_fixture: ['alloc.vec.Vec.remove'],
  llbc_live_view_fixture: [borrow, from],
  llbc_owned_text_fixture: [from],
  llbc_private_vector_observation_fixture: [from],
  wrapping_checked: ['core.num.I32.checked_neg', 'core.num.I32.wrapping_neg', 'core.num.U32.wrapping_neg']
};

function classify(name, target, result) {
  const messages = stripVTControlCharacters(result.stdout);
  const progress = stripVTControlCharacters(result.stderr);
  const lines = (messages + '\n' + progress).split(/[\r\n]/);
  const errors = lines.filter(l => l.includes('[Error]'));
  const partial = lines.filter(l => l.includes('Generated the partial file'));
  if (Object.hasOwn(failures, name)) {
    const expected = failures[name].map(m => '[Error] ' + m);
    requireLeanRejection({...result, stdout: progress, stderr: messages}, name, expected[0]);
    assert.deepEqual(errors.sort(), [...expected].sort(), name);
    assert.deepEqual(partial, ['[Info ] Generated the partial file (because of ' +
      expected.length + ' errors, including ' + new Set(expected).size + ' unique errors): ' + target]);
    assert(read(target).trim().length);
    return {stage: 'partial', errors};
  }
  success(result, name);
  assert.deepEqual(errors, []);
  assert.deepEqual(partial, []);
  assert.doesNotMatch(messages + progress, /ignoring the body|could not translate/i);
  const text = read(target);
  assert.match(text, /^namespace AuditSource$/m);
  assert.doesNotMatch(text, /\b(sorry|sorryAx|admit)\b|^\s*opaque\s/m);
  const names = [...text.matchAll(/^\s*axiom\s+([^\s:]+)/gm)].map(m => m[1]);
  assert.equal(names.length, (text.match(/\baxiom\b/g) ?? []).length);
  assert.deepEqual(names, externals[name] ?? [], name);
  return {stage: names.length ? 'external' : 'translated', names};
}

mkdirSync(out);
const report = {version, translator: hash(translator), charon: snapshot.charon, cases: {}};
const totals = {};
const seen = new Set();
for (const {name, cases, original, rust} of rows) {
  const dir = join(out, name);
  mkdirSync(dir);
  const prev = join(src, 'audit-' + name);
  const input = join(dir, 'Probe.llbc');
  copyFileSync(join(prev, 'input.llbc'), input);
  const llbc = hash(input);
  const source = original ? join(work, 'reference/tools', name + '.rs') : join(prev, 'input.rs');
  if (original) assert.equal(hash(source), original);
  else assert.equal(read(source), rust);
  const digest = hash(source);
  for (const [mode] of cases) {
    const id = 'audit/' + name + '/' + mode;
    assert(!seen.has(id));
    seen.add(id);
    const row = snapshot.cases[id];
    assert.equal(row.input, llbc);
    assert.equal(row.source, digest);
    assert.equal(row.bindings, hash(join(prev, mode + '.json')));
    assert(row.reference.js && row.reference.ts);
    assert.deepEqual(history.find(h => h[0] === id), [id, row.bindings, row.reference]);
  }
  const args = ['-backend', 'lean', input, '-dest', dir, '-namespace', 'AuditSource'];
  const result = run(translator, args);
  const stdout = hash(save(join(dir, 'stdout'), result.stdout));
  const stderr = hash(save(join(dir, 'stderr'), result.stderr));
  const file = join(dir, 'Probe.lean');
  const details = classify(name, file, result);
  if (details.stage === 'partial') {
    for (const change of [{status: 0}, {status: 2}, {signal: 'SIGTERM'}, {error: Error('spawn')},
      {stderr: result.stderr + '\nmaximum number of heartbeats reached'},
      {stdout: result.stdout + '\n[Error] extra diagnostic'}]) {
      assert.throws(() => classify(name, file, {...result, ...change}), assert.AssertionError);
    }
  }
  assert.deepEqual(readdirSync(dir).sort(), ['Probe.lean', 'Probe.llbc', 'stderr', 'stdout']);
  assert.equal(hash(input), llbc);
  assert.equal(hash(translator), report.translator);
  const counts = totals[details.stage] ??= {sources: 0, commands: 0};
  counts.sources++;
  counts.commands += cases.length;
  report.cases[name] = {args, status: result.status, stdout, stderr, source: digest,
    llbc, lean: hash(file), commands: cases.length, ...details};
}
assert.equal(seen.size, history.length);
assert.deepEqual(totals, {
  translated: {sources: 56, commands: 369},
  external: {sources: 7, commands: 63},
  partial: {sources: 2, commands: 80}
});
save(join(out, 'report.json'), {...report, totals});
console.log(totals);
