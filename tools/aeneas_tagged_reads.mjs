import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import * as paired from './aeneas_payload_pairs_cases.mjs';
import * as cases from './aeneas_tagged_reads_cases.mjs';

const pick = process.argv[7] === '--pick';
const mapping = process.argv[7] === '--map';
const binary = process.argv[7] === '--pairs';
assert.equal(process.argv.length, pick || mapping || binary ? 8 : 7);
const {names, inputs, check, lateInvalid, expected} = binary ? paired : mapping ? cases.mapped : pick ? cases.direct : cases.borrowed;
const [name] = names;
const [stage, bundle, bin, out, runtime] = process.argv.slice(2, 7).map(v => resolve(v));
const file = s => join(out, s);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
function isolated() {
  const rows = read(join(root, 'tools/cli_equivalence/inventory/isolated.jsonl'))
    .trimEnd().split('\n').map(row => JSON.parse(row)).filter(row => row.name === 'sums_0');
  assert.equal(rows.length, 1);
  return save(file('pick.rs'), rows[0].rust);
}
const source = pick ? isolated() : join(root, 'tools/payload_enum.rs');
f.receipt.extraction = f.extract('Payload', 'PayloadSource', source);
const {artifacts, header, llbc, flags} = target64(f, file, 'Payload');
const roots = ['PayloadSource.' + name], flag = binary ? '--payload-pairs' : mapping ? '--payload-maps' : '--payload-reads';
const envelope = binary ? 'aeneas_payload_pairs' : mapping ? 'aeneas_payload_maps' : 'aeneas_payload_reads';
const plain = f.invoke('plain', 'lean', f.exportArgs('Payload', roots, 'plain', flags));
f.refused(plain, 'functional enum requires a closed U32 discriminant observer',
  'uncaught exception: ', 'plain', ['.json', '.lean']);
if (binary) {
  for (const other of ['--payload-reads','--payload-maps']) {
    const tag = other.slice(2);
    f.refused(f.invoke(tag,'lean',f.exportArgs('Payload',roots,tag,[...flags,other])),
      'expected a direct exhaustive payload read', 'uncaught exception: ', tag, ['.json','.lean']);
  }
}
if (mapping) {
  for (const [other, reason] of [['--payload-reads','expected a direct payload observation'],
    ['--payload-outputs','expected u8/u32 matcher']]) {
    const tag = other.slice(2);
    f.refused(f.invoke(tag,'lean',f.exportArgs('Payload',roots,tag,[...flags,other])),
      reason, 'uncaught exception: ', tag, ['.json','.lean']);
  }
}
f.run('export', 'lean', f.exportArgs('Payload', roots, 'unit', [...flags, flag]));
const doc = file('unit.json'), cert = file('unit.lean');
const unit = load(doc)[envelope];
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
const count = pick || mapping || binary ? 1 : 2;
assert.deepEqual(unit.functions.map(f => f.name), count === 1 ? roots : [...roots,'PayloadSource.size']);
requireClosedCompletion(kernel('positive', cert), proof, name, count);
{
  // Repeat a field or use the wrong argument while repairing every byte
  // witness. Reject the changed operand at the original source claim.
  const dir = file('wrong');
  mkdirSync(dir);
  const [before,after,from,to] = binary
    ? ['["field",1,0,["local",1]]','["field",1,0,["local",0]]','(.field 1 0 (.local 1))','(.field 1 0 (.local 0))']
    : ['["field",2,1,["local",0]]','["field",2,0,["local",0]]','(.field 2 1 (.local 0))','(.field 2 0 (.local 0))'];
  assert.equal(read(doc).split(before).length, 2);
  save(join(dir, 'unit.json'), read(doc).replace(before, after));
  const wrong = mutateProgramCertificate(proof, count - 1, from, to, before, after);
  const coherent = withoutSourceProofs(wrong);
  requireClosedCompletion(kernel('coherent', save(join(dir, 'Bytes.lean'), coherent)),
    coherent, 'coherent payload mutation', count, 'callee-only');
  const changed = save(join(dir, 'Changed.lean'), wrong);
  f.checkFalseClaim('forged', 'changed payload operand', changed, 'source_eq' + (count - 1));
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
const reader = u => u.functions.at(-1).body;
const pairArm = u => binary ? reader(u)[3][3] : mapping ? reader(u)[2][3][2] : reader(u)[2][3];
const guard = 'expected one guarded match on the original payload argument';
const badTree = 'expected ordered binary payload decisions';
const disagree = binary ? 'functional decisions disagree with source payload observations' :
  'functional arms disagree with source payload observations';
const layout = 'invalid functional payload layout';
const stale = 'Aeneas source artifact byte binding mismatch';
const signature = binary ? 'expected one binary payload reader' : 'expected one unary payload reader and at most one helper';
const nominal = 'Aeneas payload output disagrees with Rust signature or nominal layout';
const forwarding = 'invalid payload forwarding call';
const edits = [
  ['ordinary', () => {}, 'Aeneas scalar JSON: unknown field ' +
    '`' + envelope + '`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column ' + (envelope.length + 3)],
  ['no-evidence', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['wrong-lean', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ['wrong-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, stale],
  ['bad-selector', (_, s) => { s.exports[0].function = 1; }, guard],
  ['foreign-identity', u => { for (const r of u.records) r.name = 'Other.' + r.name; }, nominal],
  ['other-constructor', u => { u.records[0].fields[0].name = 'Other'; u.records[1].name = type + '.Other'; }, nominal],
  ['wrong-field-index', u => { u.records[2].fields[1].name = '_0'; }, 'expected positional payload field'],
  ['guess-label', u => { u.records[2].fields[0].name = 'w'; }, 'expected positional payload field'],
  ['wrong-child', u => { u.records[0].fields[2].ty.option.record = 2; }, layout],
  ['wrong-result', u => { u.functions.at(-1).result = 'bool'; }, signature],
  ['wrong-input', u => { u.functions[0].parameters[0].record = 2; }, signature],
  ['swapped-reads', u => { const arm = pairArm(u); [arm[1],arm[2]] = [arm[2],arm[1]]; }, disagree],
  ['repeated-read', u => { pairArm(u)[2] = pairArm(u)[1]; }, binary ? badTree : disagree],
  ...binary ? [
    ['missing-second', u => { u.functions[0].parameters.pop(); }, signature],
    ['wrong-second', u => { u.functions[0].parameters[1].record=1; }, signature],
    ['wrong-receiver', u => { reader(u)[3][1][3][1]=0; }, badTree],
    ['wrong-guard', u => { reader(u)[2][3][1][2][1]=1; }, disagree],
    ['guard-reused', u => { reader(u)[2][3][2][1][2]=0; }, disagree],
    ['wrong-fallthrough', u => { reader(u)[3][2][3][1][1]=7; }, disagree],
    ['missing-branch', u => { reader(u)[3][2][2][2]=['ret',['literal',0]]; }, badTree],
  ] : mapping ? [
    ['empty-sum', u => { reader(u)[2][2][3][1][2][2] = ['none',{record:3}]; }, guard],
    ['wrong-default', u => { reader(u)[2][2][2] = reader(u)[2][2][3]; }, guard],
    ['changed-variant', u => { reader(u)[3] = reader(u)[2][2][3]; }, disagree],
    ['stale-addition', u => { reader(u)[2][3][3] = reader(u)[2][2][3]; }, guard],
  ] : [
    ['changed-empty', u => { reader(u)[2][2][3][1][1] = 1; }, disagree],
    ['wrong-default', u => { reader(u)[2][2][2] = ['ret',['literal',0]]; }, guard],
  ],
  ['missing-arm', u => { reader(u)[2] = reader(u)[2][2]; }, binary ? badTree : guard],
  ['wrong-local', u => { pairArm(u)[1][3][1] = binary ? 2 : 1; }, 'out-of-scope scalar value'],
  ['extra-function', u => { u.functions.push({...u.functions.at(-1),name:'Other.f'}); }, mapping ? 'expected one unary payload map' : pick ? forwarding : signature],
  ...pick || mapping || binary ? [] : [
    ['wrong-helper', u => { u.functions[0].body[1] = u.functions[1].name = 'PayloadSource.light'; }, guard],
    ['bypass-helper', u => { u.functions[0].body = u.functions[1].body; }, forwarding],
  ],
];
for (const [label, edit, error] of edits) {
  const u = load(doc), s = load(manifest), bad = file(label + '.mjs');
  edit(u[envelope], s);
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
if (pick) copyFileSync(join(root,'tools/aeneas_classify_native.rs'), harness);
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on', harness, '-o', native]);
const lines = inputs.map(args => (pick ? '' : name + ' ') + args.join(' ')).join('\n') + '\n';
const rows = f.run('rows', native, [], lines);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
lateInvalid(await moduleAt(js), false);
lateInvalid(await moduleAt(legacy), true);
f.receipt.stricterLateRefusals = 3;
f.receipt.hashes = Object.fromEntries(['unit.json','unit.lean','Payload.llbc','Payload.lean',
  'aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts','selection.json','bindings.json','scalar.mjs','rows.stdout']
  .map(name => [name,hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas live payload reads', name, f.receipt.result);
