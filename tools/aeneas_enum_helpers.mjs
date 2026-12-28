// The enum and its observer stay internal to the original scalar roots.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseBranch, falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireEnumCompletion} from './aeneas_enum_checks.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_enum_helpers_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Numeric', 'Codes', join(root, 'tools/numeric_enum.rs'));
const roots = names.map(name => 'Codes.' + name);
const observer = 'Codes.Mode.code';
const mode = ['--enum-helpers'];
const reason = 'expected scalar roots with internal enum discriminant helpers';
for (const [label, selected, flags, diagnostic] of [
  ['ordinary', roots, [], 'functional enum parameters require a separate decoder'],
  ['public', [...roots, observer], mode, reason],
  ['no-observer', [roots[1]], mode, reason],
]) {
  const result = f.invoke(label, 'lean', f.exportArgs('Numeric', selected, label, flags));
  f.refused(result, diagnostic, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Numeric', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc);
assert.deepEqual(unit.functions.map(fn => fn.name), [...roots, observer]);
assert.deepEqual(unit.enums, [{name: 'Codes.Mode', discriminants: [8, 2, 4294967295]}]);
assert.deepEqual(unit.functions.at(-1).parameters, [{enum: 0}]);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
function complete(label, path, document, kind) {
  const result = kernel(label, path);
  requireEnumCompletion(result, read(path), document, label, kind);
  const ledgers = [...result.stdout.matchAll(/^'AeneasCallsArtifact\.decodePrivateEnum0_(roundtrip|sound)' /gm)];
  assert.deepEqual(ledgers.map(m => m[1]), ['roundtrip', 'sound']);
  for (const [, axioms] of result.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(', ').every(name => ['propext', 'Classical.choice', 'Quot.sound'].includes(name)));
}
complete('positive', cert, unit, 'whole');

// Replace Stop with another valid constructor in the caller. The new
// bytes and callee equations still check. The source claim must fail.
const wrong = file('wrong');
mkdirSync(wrong);
const before = '["enum_literal",0,4294967295]', after = '["enum_literal",0,8]';
assert.equal(read(doc).split(before).length, 2);
const changed = save(join(wrong, 'unit.json'), read(doc).replace(before, after));
const forged = mutateProgramCertificate(proof, 0,
  '.enumLiteral 0 ⟨4294967295,', '.enumLiteral 0 ⟨8,', before, after);
complete('coherent', save(join(wrong, 'Coherent.lean'), withoutSourceProofs(forged)), load(changed), 'callee-only');
// The false equality is under the true branch. Check its exact Lean
// diagnostic and both constructors, without widening the generic classifier.
const path = save(join(wrong, 'Forged.lean'), forged);
falseBranch(kernel('Forged', path), path, 'changed enum constructor',
  /⊢ p0 = true →\s+\(Std\.bind Codes\.Mode\.Start\.code [^\n]+ =\s+Std\.bind Codes\.Mode\.Stop\.code /);
const stale = save(join(wrong, 'Stale.lean'), proof);
falseClaim(kernel('Stale', stale), 'stale enum bytes', stale, 'json_matches');

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest]);
}
matchPair(js, file('repeat.mjs'));
for (const [label, selected, diagnostic] of [
  ['escape', roots, 'export must refer to a selected root'],
  ['reselect', [...roots, observer], 'UnsupportedSignature'],
]) {
  const edited = {...selection, roots: selected, exports: [{name: 'observe', function: roots.length}]};
  const dest = file(label + '.mjs');
  absent(pair(dest));
  const result = f.invoke(label, emit, ['aeneas', doc, save(file(label + '.json'), edited), dest]);
  refusal(result, label, 'scalar unit refused: ' + diagnostic, pair(dest));
}
const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
f.run('legacy', legacyReference(bin), [file('Numeric.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_enum_helpers_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Numeric.llbc', 'Numeric.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas internal enum observers', f.receipt.result);
