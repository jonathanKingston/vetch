// Check an actual signed instantiation and both orders of the two fields.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, expected, names} from './aeneas_signed_copy_records_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Generics', 'Choices', join(root, 'tools/generics.rs'));
const mode = ['--signed-copy-records'], roots = ['Choices.make_pair'];
const kernel = (name, path) => f.invoke(name, 'lean', [...f.kernel, path]);
const shape = 'expected a fresh two-field i32 record from a local Copy helper';
copyFileSync(join(root, 'tools/fixtures/SignedControls.lean'), file('SignedControls.lean'));
f.run('controls', 'lean', [...f.kernel, '-o', file('SignedControls.olean'), file('SignedControls.lean')]);
for (const [label, module, selected, flags, message] of [
  ['plain', 'Generics', roots, [], 'unsupported or erased nominal functional type: Aeneas.Std.I32'],
  ['projection', 'Generics', roots, ['--copy-projections'], 'expected a closed projection through a local scalar Copy product'],
  ['scalar', 'Generics', ['Choices.swapped_left'], mode, shape],
  ['open', 'Generics', ['Choices.swap'], mode, 'polymorphic source declaration'],
  ['extra', 'Generics', [...roots, 'Choices.swapped_flag'], mode, 'expected one direct signed Copy record'],
  ...['wrongCopy', 'foreign', 'repeatedInput', 'wrongHelper', 'discarded'].map(name =>
    [name, 'SignedControls', ['SignedControls.' + name], mode, shape]),
]) {
  const args = f.exportArgs(module, selected, label, flags);
  f.refused(f.invoke(label, 'lean', args), message, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
const emit = join(bin, 'scalar-unit-emit');
const selection = (roots, name) => ({roots, exports: [{name, function: 0}], boundary: 'checked_rust_scalars'});
const other = ['SignedControls.renamed'];
f.run('renamed', 'lean', f.exportArgs('SignedControls', other, 'other', mode));
const changedNames = load(file('other.json'));
assert.deepEqual(changedNames.functions[0].body, ['ret', ['record', 0, [['param', 1], ['param', 0]]]]);
assert.deepEqual(changedNames.records[0].fields.map(x => x.name), ['fst', 'snd']);
requireClosedCompletion(kernel('other', file('other.lean')), read(file('other.lean')), 'other order', 1);
const otherJS = file('other.mjs');
f.run('emit-other', emit, ['aeneas', file('other.json'), save(file('other-spec.json'),
  selection(other, 'reverse')), otherJS, ...mode]);
assert.deepEqual((await moduleAt(otherJS)).reverse(-7, 12), {fst: 12, snd: -7});

f.run('export', 'lean', f.exportArgs('Generics', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc);
assert.deepEqual(unit.records, [{name: 'Choices.Pair', fields: [
  {name: 'left', ty: 'i32'}, {name: 'right', ty: 'i32'},
]}]);
assert.deepEqual(unit.functions, [{name: roots[0], parameters: ['i32', 'i32'], result: {record: 0},
  body: ['ret', ['record', 0, [['param', 0], ['param', 1]]]]}]);
assert.equal(proof.split('conv_rhs => rw [_root_.Choices.make_pair.eq_def, _root_.Choices.swap.eq_def]').length, 2);
requireClosedCompletion(kernel('positive', cert), proof, 'signed Copy record', 1);
for (const [label, from, to] of [['Left', 0, 1], ['Right', 1, 0]]) {
  const dir = file(label);
  mkdirSync(dir);
  const before = JSON.stringify(['param', from]), after = JSON.stringify(['param', to]);
  save(join(dir, 'unit.json'), read(doc).replace(before, after));
  const forged = mutateProgramCertificate(proof, 0, '(.param ' + from + ')', '(.param ' + to + ')', before, after);
  const coherent = withoutSourceProofs(forged);
  const bytes = save(join(dir, 'Coherent.lean'), coherent);
  requireClosedCompletion(kernel('bytes-' + label, bytes), coherent, label, 1, 'callee-only');
  for (const [key, text, claim] of [['Forged', forged, 'source_eq0'], ['Stale', proof, 'json_matches']]) {
    const path = save(join(dir, key + '.lean'), text);
    falseClaim(kernel(key + label, path), key + label, path, claim);
  }
}

const manifest = save(file('selection.json'), selection(roots, names[0]));
const js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, ...mode]);
}
matchPair(js, file('repeat.mjs'));
const bad = 'expected one fresh signed two-field permutation';
const order = 'signed Copy records require ordered roots with a checked scalar boundary';
const scalar = 'Aeneas scalar JSON: data did not match any variant of untagged enum Scalar at line 1 column 83';
for (const [label, edit, message = bad, flags = mode] of [
  ['version', d => { d.version = 2; }],
  ['null-target', d => { d.source_target = null; }],
  ['extra-row', d => { d.records.push(d.records[0]); }],
  ['extra-helper', d => { d.functions.push(d.functions[0]); }],
  ['repeated-field', d => { d.records[0].fields[1].name = 'left'; }],
  ['prototype', d => { d.records[0].fields[0].name = '__proto__'; }, 'unsupported functional record field'],
  ['unsigned', d => { d.functions[0].parameters[0] = 'u32'; }],
  ['wrong-field', d => { d.records[0].fields[0].ty = 'u32'; }],
  ['short-row', d => { d.records[0].fields.pop(); }],
  ['wrong-return', d => { d.functions[0].result.record = 1; }],
  ['reused', d => { d.functions[0].body[1][2][0][1] = 1; }],
  ['unknown-index', d => { d.functions[0].body[1][2][1][1] = 2; }],
  ['local', d => { d.functions[0].body[1][2][0] = ['local', 0]; }],
  ['wrong-root', (_, s) => { s.roots[0] = 'Other.make_pair'; }],
  ['wrong-export', (_, s) => { s.exports[0].function = 1; }, order],
  ['ordinary', () => {}, scalar, []],
  ['casts', () => {}, scalar, ['--signed-casts']],
]) {
  const d = load(doc), s = load(manifest), dest = file(label + '.mjs');
  edit(d, s);
  absent(pair(dest));
  const args = ['aeneas', save(file(label + '.json'), JSON.stringify(d)),
    save(file(label + '-spec.json'), s), dest, ...flags];
  refusal(f.invoke(label, emit, args), label, 'scalar unit refused: ' + message, pair(dest));
}
const bindings = save(file('bindings.json'), {owned_collections: false, export_only: names});
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [file('Generics.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_signed_copy_records_native.rs'), '-o', native]);
const rows = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Generics.llbc', 'Generics.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas signed Copy record', f.receipt.result);
