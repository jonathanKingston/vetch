// Re-extract the full generic workload. Request its three scalar wrappers
// explicitly, with the original helper still present in the Lean source.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseBranch, falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_copy_choices_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Generics', 'Choices', join(root, 'tools/generics.rs'));
const roots = names.map(name => 'Choices.' + name);
const mode = ['--word-bits'];
const mono = 'expected monomorphic direct functional call';
const shape = 'expected a direct scalar Copy choice';
copyFileSync(join(root, 'tools/fixtures/ChoiceControls.lean'), file('ChoiceControls.lean'));
f.run('controls', 'lean', [...f.kernel, '-o', file('ChoiceControls.olean'), file('ChoiceControls.lean')]);
for (const [label, module, selected, flags, diagnostic] of [
  ['ordinarySigned', 'Generics', [roots[2]], [],
    'unsupported or erased nominal functional type: Aeneas.Std.I32'],
  ['ordinaryRecursive', 'Generics', ['Choices.repeated'], [], mono],
  ['open', 'Generics', ['Choices.pick'], mode, 'polymorphic source declaration'],
  ['wrongOrder', 'ChoiceControls', ['ChoiceControls.wrongOrder'], mode,
    'expected direct bitwise operations on i32 or u32 parameters'],
  ...['wrongDictionary', 'foreign', 'otherBody'].map(name =>
    [name, 'ChoiceControls', ['ChoiceControls.' + name], mode, shape]),
]) {
  const result = f.invoke(label, 'lean', f.exportArgs(module, selected, label, flags));
  f.refused(result, diagnostic, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Generics', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc);
assert.deepEqual(unit.functions.map(fn => fn.name), roots);
for (const [i, fn] of unit.functions.entries()) {
  assert.deepEqual(fn.parameters, ['bool', fn.result, fn.result]);
  assert.equal(fn.result, ['u32', 'bool', 'i32'][i]);
  assert.deepEqual(fn.body, ['branch', ['param', 0], ['ret', ['param', 1]], ['ret', ['param', 2]]]);
  const rewrite = 'conv_rhs => rw [_root_.' + roots[i] + '.eq_def, _root_.Choices.pick.eq_def]';
  assert.equal(proof.split(rewrite).length, 2);
}
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'specialized choices', roots.length);
// Local generic inlining now reads pick_u32 without the word profile.
// Check its own source, callee and exact JSON, then compare the complete
// declaration with the independently specialized one in the word module.
f.run('ordinary', 'lean', f.exportArgs('Generics', [roots[0]], 'ordinary', []));
const plainProof = read(file('ordinary.lean'));
requireClosedCompletion(kernel('ordinaryProof', file('ordinary.lean')), plainProof, 'ordinary choice', 1);
assert.deepEqual(load(file('ordinary.json')), {version: 1, functions: [unit.functions[0]]});
const wrong = file('wrong');
mkdirSync(wrong);
const before = '["param",1]', after = '["param",2]';
save(join(wrong, 'unit.json'), read(doc).replace(before, after));
const forged = mutateProgramCertificate(proof, 0, '.param 1)', '.param 2)', before, after);
const bytes = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), bytes)),
  bytes, 'changed choice', roots.length, 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
falseBranch(kernel('Forged', path), path, 'changed choice', /⊢ p0 = true → p2\.bv = p1\.bv/);
const stale = save(join(wrong, 'Stale.lean'), proof);
falseClaim(kernel('Stale', stale), 'stale choice bytes', stale, 'json_matches');

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, ...mode]);
}
matchPair(js, file('repeat.mjs'));
for (const [label, edit] of [
  ['arm', fn => { fn.body[2][1][1] = 2; }],
  ['condition', fn => { fn.body[1][1] = 1; }],
  ['left', fn => { fn.parameters[1] = 'bool'; }],
  ['right', fn => { fn.parameters[2] = 'u8'; }],
]) {
  const altered = load(doc), dest = file(label + '.mjs');
  edit(altered.functions[0]);
  absent(pair(dest));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), altered), manifest, dest, ...mode]);
  refusal(result, label, 'scalar unit refused: expected direct bitwise operations on i32 or u32 parameters', pair(dest));
}
const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
f.run('legacy', legacyReference(bin), [file('Generics.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_copy_choices_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'ordinary.json', 'ordinary.lean',
  'Generics.llbc', 'Generics.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas scalar Copy choices', f.receipt.result);
