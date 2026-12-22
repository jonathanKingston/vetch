import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import * as cases from './aeneas_word_outputs_cases.mjs';

const pick = process.argv[7] === '--pick';
assert.equal(process.argv.length, pick ? 8 : 7);
const {names, inputs, check, expected} = pick ? cases.either : cases;
const [name] = names;
const [stage, bundle, bin, out, runtime] = process.argv.slice(2, 7).map(v => resolve(v));
const file = s => join(out, s);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
function isolated() {
  const rows = read(join(root, 'tools/cli_equivalence/inventory/isolated.jsonl'))
    .trimEnd().split('\n').map(row => JSON.parse(row)).filter(row => row.name === 'sums_1');
  assert.equal(rows.length, 1);
  return save(file('pick.rs'), rows[0].rust);
}
const source = pick ? isolated() : join(root, 'tools/payload_enum.rs');
f.receipt.extraction = f.extract('Payload', 'PayloadSource', source);
const {artifacts, header, llbc, flags} = target64(f, file, 'Payload');
const roots = ['PayloadSource.' + name], flag = '--payload-outputs';
const plain = f.invoke('plain', 'lean', f.exportArgs('Payload', roots, 'plain', flags));
f.refused(plain, 'functional enum requires a closed U32 discriminant observer',
  'uncaught exception: ', 'plain', ['.json', '.lean']);
f.run('export', 'lean', f.exportArgs('Payload', roots, 'unit', [...flags, flag]));
const doc = file('unit.json'), cert = file('unit.lean');
const unit = load(doc).aeneas_payload_outputs;
assert.deepEqual(unit.source_target, header);
const type = 'PayloadSource.' + (pick ? 'Pick' : 'Shape');
const variants = pick ? ['One','Two','Neither'] : ['Circle','Rect','Empty'];
assert.deepEqual(unit.records, [{name: type, fields: variants.map((name, i) =>
  ({name, ty:{option:{record:i+1}}}))}, ...variants.map((variant, i) => ({
  name: type + '.' + variant,
  fields: Array.from({length: [1,2,0][i]}, (_, j) => ({name:'_' + j,ty:'u32'})),
}))]);
const proof = read(cert);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, name, 1);
if (!pick) {
  // Copy w into h, preserving types, selection, all callee claims and exact
  // document witnesses. The original function must still disagree.
  const dir = file('wrong');
  mkdirSync(dir);
  const before = '["param",2]', after = '["param",1]';
  assert.equal(read(doc).split(before).length, 2);
  save(join(dir, 'unit.json'), read(doc).replace(before, after));
  const wrong = mutateProgramCertificate(proof, 0, '(.param 2)', '(.param 1)', before, after);
  const coherent = withoutSourceProofs(wrong);
  requireClosedCompletion(kernel('coherent', save(join(dir, 'Bytes.lean'), coherent)),
    coherent, 'coherent payload mutation', 1, 'callee-only');
  const changed = save(join(dir, 'Changed.lean'), wrong);
  f.checkFalseClaim('forged', 'changed payload operand', changed, 'source_eq0');
  const stale = save(join(dir, 'Stale.lean'), proof);
  f.checkFalseClaim('stale', 'stale payload bytes', stale, 'json_matches');
}

const selection = {roots, exports:[{name,function:0}], boundary:'checked_rust_scalars', source_artifacts:artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
assert.doesNotMatch(read(js), /\bimport\b/);
const fields = 'invalid functional payload layout';
const invalid = 'expected a closed scalar payload constructor';
const nominal = 'Aeneas payload output disagrees with Rust signature or nominal layout';
const stale = 'Aeneas source artifact byte binding mismatch';
const first = u => u.functions[0].body[2][1][2];
for (const [label, edit, error = invalid] of [
  ['extra-root', u => u.functions.push(u.functions[0])],
  ['no-evidence', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['wrong-lean', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ['wrong-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, stale],
  ['bad-selector', (_, s) => { s.exports[0].function = 1; }, 'invalid payload output boundary'],
  ['foreign-identity', u => { for (const r of u.records) r.name = 'Other.' + r.name; }, nominal],
  ['other-constructor', u => { u.records[0].fields[0].name = 'Other'; u.records[1].name = type + '.Other'; }, nominal],
  ['extra-field', u => { u.records[3].fields.push({name:'_0',ty:'bool'}); }, 'functional record field count mismatch'],
  ['wrong-field-index', u => { u.records[2].fields[1].name = '_0'; }, 'expected positional payload field'],
  ['guess-label', u => { u.records[2].fields[0].name = 'w'; }, 'expected positional payload field'],
  ['wrong-child', u => { u.records[0].fields[2].ty.option.record = 2; }, fields],
  ['wrong-slot', u => { first(u)[1][1].record = 1; }],
  ['swapped-slots', u => { first(u).reverse(); }],
  ['second-active', u => { first(u)[2] = ['some',['record',3,[]]]; }],
  ['none-active', u => { first(u)[0] = ['none',{record:1}]; }],
  ['missing-slot', u => { first(u).pop(); }],
  ['recursion', u => { first(u)[0][1][2][0] = ['call', roots[0], []]; }],
  ['unknown-parameter', u => { first(u)[0][1][2][0] = ['param',99]; }, 'unknown parameter'],
  ['ordinary', () => {}, 'Aeneas scalar JSON: unknown field ' +
    '`aeneas_payload_outputs`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 25'],
]) {
  const u = load(doc), s = load(manifest), bad = file(label + '.mjs');
  edit(u.aeneas_payload_outputs, s);
  absent(pair(bad));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), JSON.stringify(u)),
    save(file(label + '-spec.json'), s), bad, ...label === 'ordinary' ? [] : [flag]]);
  refusal(result, label, 'scalar unit refused: ' + error, pair(bad));
}

const bindings = save(file('bindings.json'), {export_only:names});
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
const harness = pick ? file('native.rs') : join(root,'tools/payload_enum_native.rs');
if (pick) copyFileSync(join(root,'tools/aeneas_pick_native.rs'), harness);
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on', harness, '-o', native]);
const lines = inputs.map(args => (pick ? '' : 'shape ') + args.join(' ')).join('\n') + '\n';
const rows = f.run('rows', native, [], lines);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
f.receipt.hashes = Object.fromEntries(['unit.json','unit.lean','Payload.llbc','Payload.lean',
  'aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts','selection.json','bindings.json','scalar.mjs','rows.stdout']
  .map(name => [name,hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas enum output', name, f.receipt.result);
