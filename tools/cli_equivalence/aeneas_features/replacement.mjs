// Reuse the direct-call Rust witness and pinned printer for one isolated
// replacement. The source target and the public ABI always use the original
// Charon program, never the monomorphized translator input.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join} from 'node:path';
import {bindBorrowedText} from '../../aeneas_borrowed_text_externals.mjs';
import {replacementLiterals} from '../../aeneas_promoted_printer.mjs';
import {specializePatterns} from '../../aeneas_text_specialization.mjs';
import {hash, load, root, save} from '../../cli_parity/checks.mjs';

export function replacement(run, dir) {
  const input = join(dir, 'Probe.llbc');
  const plan = join(dir, 'plan.json');
  const before = hash(input);
  // Reuse Cargo's compiled test within this one source directory.
  // Each selection executes the witness again and writes a fresh plan.
  const {stdout} = run('authority', 'env', [
    'AENEAS_NAMED_INPUT=' + input, 'AENEAS_PATTERN_PLAN=' + plan, 'CARGO_PROFILE_TEST_DEBUG=0',
    'CARGO_INCREMENTAL=0', 'cargo', 'test', '--locked', '--offline', '-j1',
    '--manifest-path', join(root, 'emitter/Cargo.toml'), '--target-dir', join(dir, '..', 'authority-build'),
    '--lib', 'scalar_core::owned_text::prefix::aeneas::exact_borrowed_replace', '--', '--exact', '--ignored'
  ]);
  assert.match(stdout, /test result: ok\. 1 passed; 0 failed/);
  assert.equal(hash(input), before);
  const witness = load(plan);
  assert.deepEqual(Object.keys(witness.roles), ['replace']);
  assert.equal(witness.sites.length, 1);
  const original = load(input);
  const project = checked => {
    const doc = structuredClone(original);
    assert.deepEqual(specializePatterns(doc.translated, checked), {[witness.roles.replace]: 1});
    return doc;
  };
  assert.throws(() => project({...witness, sites: []}), /unwitnessed pattern instance/);
  const dest = join(dir, 'projected');
  mkdirSync(dest);
  const projected = save(join(dest, 'Probe.llbc'), project(witness));
  function bind(source) {
    const literals = replacementLiterals(source, original, witness);
    const bound = bindBorrowedText(literals, {directReplace: true});
    assert.equal(bound.split(':= AeneasBorrowedText.replace').length, 2);
    assert.doesNotMatch(bound, /^axiom |\bsorry(?:Ax)?\b|\badmit\b/m);
    return bound;
  }
  return {projected, bind, receipts: {input: before, plan: hash(plan), projected: hash(projected)}};
}
