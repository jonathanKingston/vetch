// The full word module has one additional guarded remainder theorem.
// Its individual exports use their existing, narrower proof modes.
import assert from 'node:assert/strict';
import {copyFileSync} from 'node:fs';
import {target64} from '../../aeneas_target64_fixture.mjs';
import {bindWordNegations} from '../../aeneas_wrapping_neg_binding.mjs';
import {hash, load, read, save} from '../../cli_parity/checks.mjs';

export function linkMethods(f, file) {
  const raw = file('Probe.lean'), input = file('Probe.llbc');
  const linked = bindWordNegations(read(raw), load(input));
  assert.doesNotMatch(linked, /^\s*(?:axiom|opaque)\s|\b(?:sorry|admit|sorryAx)\b/m);
  for (const name of ['U32.wrapping_neg', 'I32.wrapping_neg', 'I32.checked_neg']) {
    const axiom = 'axiom core.num.' + name + ' : ';
    assert.equal(read(raw).split(axiom).length, 2);
    assert.throws(() => bindWordNegations(read(raw).replace(axiom, axiom + 'Nat → '), load(input)),
      assert.AssertionError);
  }
  copyFileSync(input, file('Linked.llbc'));
  save(file('Linked.lean'), linked);
  f.run('link', 'lean', [...f.kernel, '-o', file('Linked.olean'), file('Linked.lean')]);
  const binding = target64(f, file, 'Linked');
  assert.equal(binding.header.llbc_sha256, hash(input));
  return binding;
}

export function methodProfile(stem, binding) {
  if (stem === 'module' || stem === 'checked_rem_i32') {
    const all = stem === 'module';
    const mode = all ? '--word-methods' : '--signed-remainder';
    return {
      emit: [mode], export: [...binding.flags, mode], field: all ? 'guarded_word_methods' : 'guarded_signed_rem',
      helpers: all ? ['or_zero', 'found'] : [], source: binding.artifacts
    };
  }
  if (stem.startsWith('wrapping_'))
    return {emit: ['--word-bits'], export: ['--word-bits'], helpers: []};
  assert(stem.startsWith('checked_'));
  const helpers = stem.endsWith('_u32') ? ['or_zero'] :
    ['checked_neg_i32', 'checked_sub_i32'].includes(stem) ? ['found'] : [];
  return {emit: ['--checked-words'], export: ['--checked-words'], helpers};
}

export function requireGuard(proof, ledger, selected) {
  const expected = selected.flatMap((name, i) =>
    ['checked_rem_i32', 'rem_i32'].includes(name) ? ['checked_eq' + i] : []);
  for (const matches of [
    proof.matchAll(/^theorem (checked_eq\d+)\b/gm),
    proof.matchAll(/^#print axioms (checked_eq\d+)$/gm),
    ledger.matchAll(/^'AeneasCallsArtifact\.(checked_eq\d+)' depends on axioms:/gm)
  ]) assert.deepEqual([...matches].map(m => m[1]), expected);
}
