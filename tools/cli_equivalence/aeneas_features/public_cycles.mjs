import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync} from 'node:fs';
import {join} from 'node:path';
import {hash, load, moduleAt, read, root, run, save, success} from '../../cli_parity/checks.mjs';
import {check, expected, input, names} from '../../aeneas_loop_module_cases.mjs';
import {observeCycle} from '../../observe_silent_cycle.mjs';
import {cycleLaw, projectCycle} from './checked_cycle.mjs';
import {requireLeanSuccess} from '../../lean_rejection.mjs';

export function verifyCycle(dir, receipt, original) {
  const file = name => join(dir, name);
  assert.deepEqual(receipt.names, names.map(n => 'AuditSource.' + n));
  const {selection, verify} = projectCycle(readFileSync(original), receipt.names);
  assert.deepEqual(selection.ids, [selection.witness.roots[7]]);
  assert.deepEqual(selection.changes, [{id: selection.witness.roots[3], len: 15, added: 1}]);
  assert.equal(selection.exits, true);
  const plan = load(file('selection.json')), bytes = readFileSync(file('Cycle.llbc'));
  verify(plan, bytes);
  assert.deepEqual(receipt.cycle, {law: hash(file('Silent.lean')), selection: hash(file('selection.json')),
    projection: hash(file('Cycle.llbc'))});
  assert.equal(read(file('Silent.lean')), cycleLaw(selection));
  assert.equal(hash(file('Routing.lean')), hash(join(root, 'proof/AeneasOuterBreak.lean')));
  const result = label => ({...receipt.commands.find(c => c.label === label),
    stdout: read(file(label + '.stdout')), stderr: read(file(label + '.stderr'))});
  requireLeanSuccess(result('routing'), 'exit', "'AeneasOuterBreak.exitLaw' does not depend on any axioms");
  requireLeanSuccess(result('routing'), 'prefix', "'AeneasOuterBreak.prefixLaw' depends on axioms: [propext]");
  for (const id of ['silent', 'noExit', 'original', 'callee', 'translated'])
    requireLeanSuccess(result('silent'), id, "'SilentCycle." + id + "' depends on axioms: [propext, Classical.choice, Quot.sound]");
  for (const tamper of [
    v => v.witness.roots.reverse(), v => v.ids[0]++, v => v.index--, v => v.changes[0].len--,
    v => v.changes.pop(), v => v.name = names[0], v => v.exits = false
  ]) {
    const forged = structuredClone(plan);
    tamper(forged);
    assert.throws(() => verify(forged, bytes), {code: 'ERR_ASSERTION'});
  }
  assert.throws(() => verify(plan, readFileSync(original)), /cycle projection mismatch/);
  assert.throws(() => verify(plan, Buffer.concat([bytes, Buffer.from(' ')])), /cycle projection mismatch/);
}

export async function checkCycles(_work, out, files) {
  const {legacy, candidate} = files.loops;
  const driver = join(root, 'tools/loop_native.rs'), native = join(out, 'native');
  success(run('rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on', driver, '-o', native]), 'rustc');
  const rows = success(spawnSync(native, [], {encoding: 'utf8', input, timeout: 60000}), 'native loops');
  assert.equal(rows.trimEnd().split('\n').length, 275);
  for (const path of [legacy, candidate]) assert.deepEqual(check(await moduleAt(path), rows), expected);
  const prefix = observeCycle(read(candidate));
  assert.deepEqual(prefix, {dispatches: 1281, rounds: 256});
  return {expected, prefix, driver: hash(driver), rows: hash(save(join(out, 'native.txt'), rows))};
}
