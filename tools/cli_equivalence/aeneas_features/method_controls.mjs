// Check both forms of checked_rem_i32 against their own artifact bindings.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {artifacts, hash, load, matchPair, pair, read, refusal, run, save, success}
  from '../../cli_parity/checks.mjs';
import {requireGuard} from './audit_methods.mjs';

assert.equal(process.argv.length, 5);
const [build, work, out] = process.argv.slice(2).map(p => resolve(p));
const emitter = join(build, 'target/debug/scalar-unit-emit');
const path = join(work, 'report.json');
const report = load(path);
assert(report.complete && report.identities.compiler === hash(emitter));
assert.equal(Object.keys(report.cases).length, 48);
mkdirSync(out);
const failures = {};
for (const [stem, field, mode] of [
  ['module', 'guarded_word_methods', '--word-methods'],
  ['checked_rem_i32', 'guarded_signed_rem', '--signed-remainder']
]) {
  const all = stem === 'module';
  const index = Object.keys(report.proofs).indexOf(stem);
  const file = ext => join(work, 'Part' + index + ext);
  const checked = report.proofs[stem];
  const doc = file('.json'), cert = file('.lean'), spec = file('-selection.json');
  assert.equal(hash(doc), checked.document);
  assert.equal(hash(cert), checked.certificate);
  assert.equal(hash(spec), checked.manifest);
  assert.deepEqual(artifacts(file('.mjs')), checked.candidate);
  assert.deepEqual(checked.flags, [mode]);
  const ledger = read(join(work, 'kernel-' + index + '.stdout'));
  const marker = 'checked_eq' + checked.roots.indexOf('checked_rem_i32');
  requireGuard(read(cert), ledger, checked.roots);
  assert.throws(() => requireGuard(read(cert), ledger.replace(marker, 'other'), checked.roots),
    assert.AssertionError);
  const emit = (d, s, dest) => run(emitter, ['aeneas', d, s, dest, mode], {PATH: ''});
  const positive = join(out, stem + '.mjs');
  success(emit(doc, spec, positive), stem);
  matchPair(file('.mjs'), positive);
  for (const [label, edit, reason] of [
    ['stale-source', (_, spec) => { spec.source_artifacts.lean_module += ' '; },
      'Aeneas source artifact byte binding mismatch'],
    ['stale-llbc', (_, spec) => { spec.source_artifacts.llbc += ' '; },
      'Aeneas source artifact byte binding mismatch'],
    ['without-witness', (_, spec) => { delete spec.source_artifacts; },
      all ? 'word methods require source_artifacts' : 'signed remainder requires source_artifacts'],
    ['operands', body => { body[2] = ['try_signed_rem', ['param', 1], ['param', 0]]; },
      'expected an ordered direct signed remainder'],
    ['fallback', body => { body[3][2][1][1] = 8; }, all ?
      'word method disagrees with its original Rust declaration' : 'missing matching checked Rust remainder']
  ]) {
    const unit = load(doc), selection = load(spec);
    const fn = unit[field].functions[checked.roots.indexOf('checked_rem_i32')];
    assert.equal(fn.name, 'AuditSource.checked_rem_i32');
    assert.deepEqual(fn.body[2], ['try_signed_rem', ['param', 0], ['param', 1]]);
    assert.equal(fn.body[3][2][1][1], 7);
    edit(fn.body, selection);
    const key = stem + '-' + label;
    const base = join(out, key);
    const dest = base + '.mjs';
    const result = emit(save(base + '.json', unit), save(base + '-selection.json', selection), dest);
    refusal(result, key, 'scalar unit refused: ' + reason, pair(dest));
    failures[key] = reason;
  }
}
assert.equal(Object.keys(failures).length, 10);
save(join(out, 'report.json'), {comparison: hash(path), failures, complete: true});
console.log('Checked two positive outputs, two omitted proof ledgers and ten exact refusals');
