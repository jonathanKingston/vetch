// One module, including private Option consumers and the signed remainder
// that needs the original Rust witness in addition to functional equality.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {bindWordNegations} from './aeneas_wrapping_neg_binding.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {wordMethods} from './aeneas_word_bits_cases.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';

assert.equal(process.argv.length, 6);
const [stage, bundle, bin, out] = process.argv.slice(2).map(v => resolve(v));
const file = s => join(out, s);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
const {names, samples, check} = wordMethods;
const roots = names.map(name => 'BitSource.' + name);
assert.equal(roots.length, 23);
const declarations = [...roots, 'BitSource.or_zero', 'BitSource.found'];
const flag = '--word-methods';
f.receipt.extraction = f.extract('WordBits', 'BitSource', join(root, 'tools/wrapping_checked.rs'));
const original = read(file('WordBits.lean')), source = load(file('WordBits.llbc'));
const linked = bindWordNegations(original, source);
for (const name of ['U32.wrapping_neg','I32.wrapping_neg','I32.checked_neg']) {
  const axiom = 'axiom core.num.' + name + ' : ';
  assert.equal(original.split(axiom).length, 2);
  assert(!linked.includes(axiom));
  assert.throws(() => bindWordNegations(original.replace(axiom, axiom + 'Nat → '), source),
    assert.AssertionError);
}
copyFileSync(file('WordBits.llbc'), file('Linked.llbc'));
const module = save(file('Linked.lean'), linked);
f.run('linked', 'lean', [...f.kernel, '-o', file('Linked.olean'), module]);
const {artifacts, header, flags} = target64(f, file, 'Linked');
const noGuard = roots.filter(n => n !== 'BitSource.checked_rem_i32');
const failed = f.invoke('missing-guard', 'lean', f.exportArgs('Linked', noGuard, 'missing-guard', [...flags,flag]));
f.refused(failed, 'expected ordered wrapping and checked methods with one guarded remainder',
  'uncaught exception: ', 'missing-guard', ['.json','.lean']);
f.run('export', 'lean', f.exportArgs('Linked', roots, 'unit', [...flags,flag]));
const doc = file('unit.json'), cert = file('unit.lean');
const unit = load(doc).guarded_word_methods;
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(fn => fn.name), declarations);
const proof = read(cert);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
const guard = 'checked_eq' + names.indexOf('checked_rem_i32');
function completed(label, path, text, mode = 'whole') {
  const diagnostic = requireClosedCompletion(kernel(label, path), text, label, declarations.length, mode);
  assert.deepEqual([...text.matchAll(/^theorem (checked_eq\d+)\b/gm)].map(m => m[1]), [guard]);
  assert.equal(text.split('#print axioms ' + guard + '\n').length, 2);
  assert.deepEqual([...diagnostic.matchAll(/^'AeneasCallsArtifact\.(checked_eq\d+)' depends on axioms:/gm)]
    .map(m => m[1]), [guard]);
  return diagnostic;
}
completed('positive', cert, proof);
{
  // First prove the changed bytes independently of source equality.
  const dir = file('wrong');
  mkdirSync(dir);
  const from = '"wrapping_add"', to = '"wrapping_sub"';
  assert.equal(unit.functions[0].body[1][0], 'wrapping_add');
  save(join(dir, 'unit.json'), read(doc).replace(from,to));
  const wrong = mutateProgramCertificate(proof, 0, '.wrap .add', '.wrap .sub', from, to);
  const bytes = withoutSourceProofs(wrong);
  completed('coherent', save(join(dir,'Bytes.lean'), bytes), bytes, 'callee-only');
  const changed = save(join(dir,'Changed.lean'), wrong);
  falseClaim(kernel('forged', changed), 'changed wrapping operation', changed, 'source_eq0');
  const stale = save(join(dir,'Stale.lean'), proof);
  falseClaim(kernel('stale', stale), 'stale word document', stale, 'json_matches');
}
// Specialize the *nonzero* program index to the actual divergence.
// Transposing the guard inputs preserves the source and byte proofs.
{
  const line = proof.split('\n').find(s => s.startsWith('theorem ' + guard + ' '));
  const claim = line.match(/^theorem checked_eq21 \(p0 p1 : I32\) : (.*) := by$/);
  assert(claim);
  const min = '((-2147483648)#i32)', minusOne = '((-1)#i32)';
  const goal = claim[1].replaceAll('p0',min).replaceAll('p1',minusOne);
  const lemma = [
    'theorem methodMinimum : ' + goal + ' := by',
    '  have h : BitSource.checked_rem_i32 ((-2147483648)#i32) ((-1)#i32) = .ok 0#i32 := by',
    '    have hr : I32.checked_rem ((-2147483648)#i32) ((-1)#i32) = some 0#i32 := by rfl',
    '    simp [BitSource.checked_rem_i32, Aeneas.Std.lift, hr]',
    '  rw [source_eq21, h]',
    '  rfl',
    '#print axioms methodMinimum',
  ].join('\n');
  const marker = '#print axioms ' + guard + '\n';
  const control = proof.replace(marker, marker + lemma + '\n');
  assert.equal(control.split('guardSignedRem ' + min + ' ' + minusOne).length, 2);
  const path = save(file('Minimum.lean'), control);
  const diagnostic = completed('minimum', path, control);
  assert.match(diagnostic, /^'AeneasCallsArtifact.methodMinimum' depends on axioms: \[propext, Classical.choice, Quot.sound\]$/m);
  const swapped = control.replace('guardSignedRem ' + min + ' ' + minusOne, 'guardSignedRem ' + minusOne + ' ' + min);
  const bad = save(file('WrongGuard.lean'), swapped);
  falseClaim(kernel('transposed-guard', bad), 'wrong remainder guard', bad, 'methodMinimum');
}
const selection = {roots, exports: names.map((name,i) => ({name, function:i})),
  boundary:'checked_rust_scalars', source_artifacts:artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
assert.doesNotMatch(read(js), /\bimport\b/);
const mismatch = 'word method disagrees with its original Rust declaration';
const invalid = 'expected ordered word methods and one guarded checked remainder';
const ordered = 'word methods require ordered scalar exports';
const stale = 'Aeneas source artifact byte binding mismatch';
const edits = [
  ['ordinary', () => {}, 'Aeneas scalar JSON: unknown field `guarded_word_methods`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 23'],
  ['unpaired', (_, s) => { delete s.source_artifacts; }, 'word methods require source_artifacts'],
  ['stale-extraction', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ['stale-charon', (_, s) => { s.source_artifacts.llbc += ' '; }, stale],
  ['reordered', (_, s) => s.exports.reverse(), ordered],
  ['missing', (_, s) => s.exports.pop(), ordered],
  ['wrong-boundary', (_, s) => { s.boundary = 'checked_rust_options'; }, ordered],
  ['swapped-roots', (_, s) => s.roots.reverse(), invalid],
  ['changed-wrapping', fs => { fs[0].body[1][0] = 'wrapping_sub'; }, mismatch],
  ['reused-operand', fs => { fs[0].body[1][2] = ['param', 0]; }, 'expected direct bitwise operations on i32 or u32 parameters'],
  ['changed-checked', fs => { fs[12].body[2][1][0] = 'checked_sub'; }, mismatch],
  ['wrong-handler', fs => { fs[12].body[3][1] = fs[24].name; },
    'expected checked word roots with immediate Option consumption'],
  ['renamed-callee', fs => {
    const renamed = 'BitSource.different';
    fs[23].name = renamed;
    for (const f of fs.slice(12, 17)) f.body[3][1] = renamed;
  }, mismatch],
  ['changed-callee', fs => { fs[23].body[2][1][1] = 9; }, mismatch],
  ['changed-signed-fallback', fs => { fs[19].body[3][2][1][1] = 8; }, mismatch],
  ['changed-remainder', fs => { fs[21].body[3][2][1][1] = 8; }, mismatch],
  ['reversed-remainder', fs => { fs[21].body[2] = ['try_signed_rem', ['param',1], ['param',0]]; },
    'expected an ordered direct signed remainder'],
  ['unguarded', fs => { fs[21].body[2] = ['ret',['checked_rem',['param',0],['param',1]]]; },
    'signed checked remainder has no Rust agreement at the minimum value'],
  ['two-remainders', fs => { fs[20].body = fs[21].body; }, invalid],
  ['missing-remainder', fs => { fs[21].body = fs[20].body; }, invalid],
];
for (const [label, edit, error] of edits) {
  const u = load(doc), s = load(manifest), bad = file(label + '.mjs');
  edit(u.guarded_word_methods.functions, s);
  absent(pair(bad));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), JSON.stringify(u)),
    save(file(label + '-spec.json'), s), bad, ...label === 'ordinary' ? [] : [flag]]);
  refusal(result, label, 'scalar unit refused: ' + error, pair(bad));
}
const bindings = save(file('bindings.json'), {owned_collections:true, export_only:names});
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [file('WordBits.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root,'tools/wrapping_checked_native.rs'), '-o', native]);
const results = f.run('rows', native, [], samples().map(row => row.join(' ')).join('\n') + '\n');
const coreRows = samples().map(([name, ...args]) => [names.indexOf(name), ...args].join(' ')).join('\n') + '\n';
const core = f.run('core', join(bin,'scalar-unit-check'), [flag, 'aeneas', doc, manifest], coreRows);
assert.equal(core, results);
const observations = check(await moduleAt(js), results);
assert.deepEqual(observations, {valid:2589, panics:0, invalid:473, signedZero:198, negativeResults:18});
assert.deepEqual(check(await moduleAt(legacy), results), observations);
f.receipt.result = observations;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'WordBits.llbc', 'WordBits.lean',
  'Linked.lean', 'Linked.llbc', 'header.json', 'selection.json', 'aeneas.mjs', 'aeneas.d.mts',
  'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout', 'core.stdout'].map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas wrapping and checked word methods', observations);
