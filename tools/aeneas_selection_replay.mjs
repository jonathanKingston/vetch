// Compare a selection on the complete LLBC input with an independent
// Charon --start-from extraction of precisely the same Rust roots.
import assert from 'node:assert/strict';
import {readFileSync, writeFileSync} from 'node:fs';
import {join} from 'node:path';
import {selectLocalRoots, checkLocalRoots} from './aeneas_local_roots.mjs';

export function replaySelection(f, file, bundle, source, crate, namespace, names, independent) {
  const full = file('Full.llbc'), scoped = file('Selected.llbc'), raw = file('Selected.lean');
  f.run('full-charon', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
    '--no-dedup-serialized-ast', '--dest-file=' + full, '--', '--crate-name=' + crate, '--crate-type=lib',
    '--edition=2024', '-C', 'overflow-checks=on', source]);
  const bytes = readFileSync(full);
  const {selected, witness} = selectLocalRoots(bytes, names);
  assert(witness.hidden.length > 0, 'expected unreachable definitions');
  writeFileSync(scoped, selected, {flag:'wx'});
  checkLocalRoots(readFileSync(full), names, readFileSync(scoped), witness);
  f.run('selected-aeneas', join(bundle, 'aeneas'), [
    '-backend', 'lean', scoped, '-dest', file('.'), '-namespace', namespace,
  ]);
  assert(readFileSync(raw).equals(readFileSync(independent)), 'selected source differs from independent root extraction');
  f.receipt.selection = {...witness, lean:f.sha(raw)};
  return {bytes, selected, witness};
}
