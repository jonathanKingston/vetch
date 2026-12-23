import assert from 'node:assert/strict';
import {mkdtempSync, rmSync, writeFileSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import test from 'node:test';
import {checkedSuite} from './cli_equivalence/aeneas_features/audit_checked.mjs';
import {root} from './cli_parity/checks.mjs';

test('an integrated refusal must match the complete forwarded Lean stream', t => {
  const dir = mkdtempSync(join(tmpdir(), 'aeneas-forwarded-'));
  t.after(() => rmSync(dir, {recursive: true, force: true}));
  const marker = 'uncaught exception: ';
  const original = marker + 'unsupported functional operation\n';
  const argv = ['-DwarningAsError=true', '--run', join(root, 'proof/RunAeneasScalar.lean')];
  const entry = {command: 'lean', label: 'ordinary', argv, signal: null, status: 1};
  // Exercise just the outer stream accounting. The fixture owns the exact
  // reason, the mutation checks, and the proof and publication receipts.
  function check({change = {}, wrapper = {}, raw = original, labels = ['ordinary'], repeat = false} = {}) {
    writeFileSync(join(dir, 'ordinary.stdout'), '');
    writeFileSync(join(dir, 'ordinary.stderr'), raw);
    const commands = [{...entry, ...change}];
    if (repeat) commands.push(entry);
    const ctx = {
      stage: dir, bin: dir, file: () => dir,
      f: {invoke: () => ({status: 0, signal: null, stdout: '', stderr: raw, ...wrapper})},
      retain: () => ({commands})
    };
    return checkedSuite(ctx, dir, 'fixture', labels);
  }
  check();
  for (const change of [
    {status: 0}, {status: 2}, {signal: 'SIGTERM'}, {error: 'timeout'}, {command: 'other'}, {argv: ['--run']}
  ]) assert.throws(() => check({change}), assert.AssertionError);
  for (const wrapper of [
    {status: 1}, {signal: 'SIGKILL'}, {error: 'ETIMEDOUT'}, {stdout: 'out of memory'},
    {stderr: ''}, {stderr: original.repeat(2)}, {stderr: original + 'unexpected progress'}
  ]) assert.throws(() => check({wrapper}), assert.AssertionError);
  for (const raw of ['', marker, original + 'out of memory', original + marker + 'unexpected',
    original + 'maximum number of heartbeats', original + 'segmentation fault'])
    assert.throws(() => check({raw}), assert.AssertionError);
  assert.throws(() => check({labels: []}), assert.AssertionError);
  assert.throws(() => check({repeat: true}), assert.AssertionError);
});
