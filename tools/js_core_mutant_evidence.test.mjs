import assert from 'node:assert/strict';
import { test } from 'node:test';
import { checkAnswer, checkComparison, checkLean, checkScope } from './js_core_mutant_evidence.mjs';

const answer = n => ({ value: { t: 'num', v: n } });
const completed = (status, stdout = '') => ({ status, stdout, stderr: '', signal: null });
const comparison = (edit = () => {}, status = 1) => {
  const report = {
    seed: 11, rejected: 100,
    tally: { dense: { 'agree-value': 99 }, shipped: { 'agree-value': 336, 'agree-throw': 67 },
      generated: { 'agree-value': 2979, stuck: 20, mismatch: 1 } },
    first: { batch: 'generated', index: 12, spec: answer(3), node: answer(4) },
  };
  edit(report);
  return completed(status, JSON.stringify(report));
};
const read = run => checkComparison(run, 3000, 400);

test('each module selection must include all three map controls', () => {
  for (const optional of [0, 200, 400]) {
    const run = comparison(r => { r.tally.shipped = { 'agree-value': optional, 'agree-throw': 3 }; });
    assert.equal(checkComparison(run, 3000, optional).mismatches, 1);
    const partial = comparison(r => { r.tally.shipped = { 'agree-value': optional, 'agree-throw': 2 }; });
    assert.throws(() => checkComparison(partial, 3000, optional), /shipped: incomplete comparison/);
  }
  assert.throws(() => checkComparison(comparison(), 3000, 403), /optional module/);
});

test('historical and truncated corpora cannot supply current mutation evidence', () => {
  const historical = comparison(r => {
    r.rejected = 63;
    r.tally.dense = { 'agree-value': 18 };
    r.tally.shipped = { 'agree-throw': 400 };
  });
  assert.throws(() => read(historical), /syntax refusal set incomplete/);
  for (const n of [18, 74, 79, 80, 84, 85, 86, 87, 88, 89, 95, 96, 97, 98, 100]) {
    const old = comparison(r => { r.tally.dense = { 'agree-value': n }; });
    assert.throws(() => read(old), /dense: incomplete comparison/);
  }
});

test('dense lookup evidence distinguishes a concrete mismatch from a stuck read', () => {
  const lookup = verdict => read(comparison(r => {
    r.tally.generated = { 'agree-value': 3000 };
    r.tally.dense = { 'agree-value': 98, [verdict]: 1 };
    r.first = verdict === 'mismatch'
      ? { batch: 'dense', index: 14, spec: answer(85), node: answer(213) } : null;
  }));
  assert.equal(lookup('mismatch').mismatches, 1);
  const stuck = lookup('stuck');
  assert.equal(stuck.mismatches, 0);
  assert.equal(stuck.inconclusive, true);
});

test('BigInt evidence retains all bits and a canonical sign', () => {
  for (const v of ['0', '18446744073709551615', '-18446744073709551615']) {
    checkAnswer({ value: { t: 'bigint', v } });
  }
  for (const v of [1, 1n, '01', '-0', '+1', '1n', '0x1', '1.5', '']) {
    assert.throws(() => checkAnswer({ value: { t: 'bigint', v } }));
  }
});

test('completed value and throw discrepancies carry a concrete witness', () => {
  assert.equal(read(comparison()).mismatches, 1);
  assert.equal(read(comparison(r => { r.first.node = { throw: true }; })).mismatches, 1);
});

test('agreement, stuck and fuel alone cannot detect a semantic mutation', () => {
  for (const [verdict, status] of [['agree-value', 0], ['stuck', 1], ['fuel', 1]]) {
    const row = read(comparison(r => {
      r.first = null;
      r.tally.generated = { [verdict]: 3000 };
    }, status));
    assert.equal(row.mismatches, 0);
    assert.equal(row.inconclusive, status !== 0);
  }
});

test('compiler and evaluator failures must stop the run', () => {
  checkLean(completed(0), 'compile');
  for (const bad of [
    completed(1, 'error: type mismatch'), completed(137), completed(0, 'JsCore.lean:1:2: error: type mismatch'),
    { ...completed(0), error: new Error('spawn ENOENT') },
    { ...completed(0), signal: 'SIGINT' },
    { ...completed(0), stderr: 'uncaught exception' },
    completed(0, 'stack overflow'), completed(0, 'maximum number of heartbeats'),
    completed(0, 'excessive memory consumption'),
  ]) assert.throws(() => checkLean(bad, 'compile'));
});

test('exit alone, spawn errors, signals or resource failures invalidate a mismatch', () => {
  for (const bad of [
    completed(1), completed(1, '1 failure(s): generated mismatch'),
    { ...comparison(), status: 0 }, { ...comparison(), status: 125 },
    { ...comparison(), status: null, signal: 'SIGKILL' },
    { ...comparison(), signal: 'SIGABRT' },
    { ...comparison(), error: new Error('ETIMEDOUT') },
    { ...comparison(), stderr: 'out of memory' },
    { ...comparison(), stdout: comparison().stdout + '\nstack overflow' },
  ]) assert.throws(() => read(bad));
});

test('incomplete, malformed, identical and non-semantic witnesses cannot be counted', () => {
  for (const edit of [
    r => { r.seed = 1; }, r => { r.rejected--; }, r => { delete r.tally.dense; },
    r => { r.tally.shipped['agree-throw']--; }, r => { r.tally.generated.stuck++; },
    r => { r.tally.generated.reject = 1; }, r => { r.tally.generated.mismatch = -1; },
    r => { r.first = null; }, r => { r.first.batch = 'dense'; }, r => { r.first.index = 3000; },
    r => { r.first.spec = r.first.node; }, r => { r.first.node = { load: 'failed' }; },
    r => { r.first.spec = { fault: 'fuel' }; }, r => { r.first.spec = { fault: 'stuck' }; },
    r => { r.first.spec = { reject: true }; }, r => { r.first.spec = { value: {} }; },
  ]) assert.throws(() => read(comparison(edit)));
});

test('a runner diagnostic or unrecognised fault must never become a comparison', () => {
  for (const row of [{ error: 'failed to parse' }, { fault: 'mismatch' }, {}, { throw: false },
    { value: { t: 'record', v: [['a', { t: 'num', v: 'wrong' }]] } },
    { value: { t: 'num', v: 1 }, fault: 'stuck' }]) assert.throws(() => checkAnswer(row));
});

test('the separate block observation needs two successful outer writes and concrete visibility', () => {
  const node = [7, 'undefined'];
  assert.equal(checkScope(completed(0, 'undefined\n'), node).mismatch, false);
  assert.equal(checkScope(completed(0, 'number\n'), node).mismatch, true);
  assert.throws(() => checkScope(completed(0, 'number\n'), [0, 'undefined']));
  for (const bad of [
    completed(0, 'stuck\n'), completed(0, 'fuel\n'), completed(1, 'number\n'),
    { ...completed(0, 'number\n'), signal: 'SIGKILL' },
    { ...completed(0, 'number\n'), stderr: 'out of memory' },
  ]) assert.throws(() => checkScope(bad, node));
});
