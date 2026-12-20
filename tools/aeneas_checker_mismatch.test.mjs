import assert from 'node:assert/strict';
import test from 'node:test';
import {requireCheckerMismatch} from './aeneas_checker_mismatch.mjs';

const file = '/out/Direct.lean';
const first = 'AeneasJsCoreCheck.chkTop tab (AeneasJsCoreCheck.calleeAt tab 1)';
const last = '(AeneasJsCoreCheck.params 2) AeneasCallsArtifact.program1 e1_choose_tree = true';
const source = ['theorem e1_choose_checks : ' + first, '    ' + last + ' := by', '  decide_closed_kernel'].join('\n');
const decision = 'decide (' + first + '\n    ' + last + ') = true';
const location = file + ':3:2: error: ';
const text = location + '(kernel) application type mismatch\n  id (Eq.refl true)\n' +
  'argument has type\n  true = true\nbut function has type\n  ' + decision + ' →\n  ' + decision + '\n';
function check(changes = {}, proof = source) {
  const run = {status: 1, signal: null, stdout: text, stderr: '', ...changes};
  return requireCheckerMismatch(run, 'edited JavaScript', file, proof, 1, 'choose');
}

test('direct kernel refusal identifies the exact edited export and decision', () => {
  assert.equal(check(), text);
  for (const stdout of [
    text.replace(file, '/other/Direct.lean'), text.replace(':3:2:', ':4:2:'),
    text.replace('program1', 'program0'), text.replace('e1_choose_tree', 'e1_other_tree'),
    text.replace('chkTop', 'kernelOnly'), text + location + 'second error',
    location + 'Reduction got stuck at AeneasJsCoreCheck.kernelOnly',
    location + 'unknown identifier\n' + text.slice(location.length),
  ]) assert.throws(() => check({stdout}));
  assert.throws(() => check({}, source.replace('decide_closed_kernel', 'decide +kernel')));
});

test('a lost process or exhausted proof budget cannot certify an edited module', () => {
  for (const result of [
    {status: 0}, {status: 2}, {status: null, signal: 'SIGKILL'}, {error: new Error('ENOENT')},
    {stderr: 'out of memory'}, {stderr: 'maximum number of heartbeats'},
    {stdout: text + 'stack overflow'}, {stderr: 'timeout exceeded'},
  ]) assert.throws(() => check(result));
});

test('a non-symbolic read needs both the computation and the checker mismatch', () => {
  const call = 'symExport 1000 program "unit.mjs" "choose" ';
  const target = ' = some e1_choose_tree.canon';
  const proof = source + '\ntheorem e1_choose_computes :\n    (' + call +
    '[.bytes, .u32]).map Tree.canon' + target + ' := by\n  decide_closed_kernel';
  const mismatch = text.replace(':3:2:', ':6:2:').replaceAll(decision,
    'decide (Option.map Tree.canon (' + call + '[Ty.bytes, Ty.u32])' + target + ') = true');
  const run = stdout => requireCheckerMismatch({status: 1, signal: null, stdout, stderr: ''},
    'read', file, proof, 1, 'choose', '[.bytes, .u32]');
  assert.equal(run(mismatch + text), mismatch + text);
  for (const diagnostic of [text, mismatch, text + text, mismatch + mismatch,
    mismatch.replace('Ty.u32', 'Ty.u8') + text]) assert.throws(() => run(diagnostic));
});
