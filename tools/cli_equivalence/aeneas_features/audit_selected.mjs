// A mixed source cannot be fed whole to the stock translator. Keep
// its LLBC for the original compiler, and re-extract the selected Rust
// declarations independently. The selection witness must reproduce the
// same Aeneas source, including the original signed literal spelling.
import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {join} from 'node:path';
import {replaySelection} from '../../aeneas_selection_replay.mjs';
import {signedPatterns} from '../../aeneas_signed_patterns.mjs';
import {requireLeanRejection, requireLeanSuccess} from '../../lean_rejection.mjs';
import {hash, load, read, save} from '../../cli_parity/checks.mjs';

export const integers = [
  'add_i32', 'sub_i32', 'mul_i32', 'div_i32', 'rem_i32', 'neg_i32', 'less_i32',
  'at_most_i32', 'equal_i32', 'offset', 'sign', 'i32_to_u32', 'u32_to_i32'
];

export function integerProfile(stem, target) {
  assert(integers.includes(stem));
  if (stem === 'rem_i32') {
    const mode = '--signed-remainder';
    return {export: [...target.flags, mode], emit: [mode], source: target.artifacts,
      header: target.header, field: 'guarded_signed_rem', helpers: []};
  }
  const mode = stem.includes('_to_') ? '--signed-casts' : '--word-bits';
  return {export: [mode], emit: [mode], helpers: []};
}

export function extractIntegers(f, file, bundle, rust, names) {
  assert.deepEqual(names, integers);
  const namespace = 'AuditSource';
  const crate = 'signed_float';
  const input = file('Raw.llbc'), raw = file('Raw.lean');
  f.run('charon', join(bundle, 'charon'), [
    'rustc', '--preset=aeneas', '--sysroot=default', '--no-dedup-serialized-ast',
    ...names.flatMap(name => ['--start-from', crate + '::' + name]),
    '--dest-file=' + input, '--', '--crate-name=' + crate, '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', rust
  ]);
  f.run('translate', join(bundle, 'aeneas'), [
    '-backend', 'lean', input, '-dest', file('.'), '-namespace', namespace
  ]);
  replaySelection(f, file, bundle, rust, crate, namespace, names, raw);
  const text = read(raw);
  const line = text.split('\n').findIndex(s => s.startsWith('def sign ')) + 1;
  assert(line > 0);
  const errors = requireLeanRejection(f.invoke('raw', 'lean', [...f.kernel, raw]), 'signed raw pattern');
  assert.deepEqual(errors.split('\n').filter(s => s.includes('error:')), [
    raw + ':' + line + ':47: error: Failed to compile pattern matching: Stuck at',
    raw + ':' + line + ':47: error: elabDoMatch: `sorryAx` is not a matcher'
  ]);
  const data = load(input);
  const binding = signedPatterns(text, data);
  assert.deepEqual(binding.tags, [-1, 0, 1]);
  assert.equal(binding.source, text.replace('(-1)#iscalar', '4294967295#iscalar'));
  assert.throws(() => signedPatterns(text.replace('(-1)#iscalar', '(-2)#iscalar'), data), /pattern spelling/);
  const residues = save(file('Residues.lean'), 'import Aeneas\nopen Aeneas Aeneas.Std\n' +
    binding.equations.map(e => e.proof).join('\n') + '\n');
  assert.equal(binding.equations.length, 1);
  const ledger = requireLeanSuccess(f.invoke('residues', 'lean', [...f.kernel, residues]),
    'signed residue', "'signedPattern0'");
  assert.match(ledger, /^'signedPattern0' (?:depends on axioms: \[(?:(?:propext|Classical.choice|Quot.sound)(?:, )?)+\]|does not depend on any axioms)$/m);
  const probe = save(file('Probe.lean'), binding.source);
  copyFileSync(input, file('Probe.llbc'));
  f.run('bound', 'lean', [...f.kernel, '-o', file('Probe.olean'), probe]);
  return {rust: hash(rust), llbc: hash(file('Full.llbc')), selected: hash(input), raw: hash(raw),
    residues: hash(residues), Probe: hash(probe)};
}
