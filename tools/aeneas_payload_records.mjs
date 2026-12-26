// Bind a real scalar constructor call and the containing record separately.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import * as records from './aeneas_payload_records_cases.mjs';
import * as observations from './aeneas_payload_observers_cases.mjs';

const observe = process.argv[7] === '--observe';
const {check, expected, inputs, names} = observe ? observations : records;
const [entry] = names;
const count = observe ? 4 : 2;

assert.equal(process.argv.length, observe ? 8 : 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2, 7).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const rust = join(root, 'tools/payload_enum.rs');
f.receipt.extraction = f.extract('Payload', 'AuditSource', rust, false, 'payload_enum');
const {artifacts, header, llbc, flags} = target64(f, file, 'Payload');
const roots = ['AuditSource.' + entry], mode = '--payload-records';
const bad = 'expected a fresh record with one scalar payload constructor';
for (const [label, targets, extra, message] of [
  ['other-scope', roots, ['--payload-outputs'], 'expected a monomorphic payload enum'],
  ['alone', ['AuditSource.shape'], [mode], bad],
]) {
  const args = f.exportArgs('Payload', targets, label, [...flags, ...extra]);
  f.refused(f.invoke(label, 'lean', args), message, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Payload', roots, 'unit', [...flags, mode]));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const {aeneas_payload_records: unit} = load(doc);
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(x => x.name), [...roots,
  ...observe ? ['AuditSource.tag', 'AuditSource.size'] : [], 'AuditSource.shape']);
assert.deepEqual(unit.records.at(-1), {name: 'AuditSource.Tagged', fields: [
  {name: 'id', ty: 'u32'}, {name: 'shape', ty: {record: 0}},
]});
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, entry, count);

// Change a caller argument and a helper body independently.
// Each forged document must still match its own bytes.
for (const [index, label, oldTerm, newTerm, before, after, edit] of observe ? [
  [0, 'Caller', '(.param 2)', '(.param 0)', ['param', 2], ['param', 0], (b, x) => { b[2][2][2] = x; }],
  [2, 'Reader', '(.literal ⟨0, by decide⟩)', '(.literal ⟨1, by decide⟩)',
    ['literal', 0], ['literal', 1], (b, x) => { b[2][2][3][1] = x; }],
] : [
  [0, 'Caller', '(.param 2)', '(.param 0)', ['param', 2], ['param', 0], (b, x) => { b[2][2][1] = x; }],
  [1, 'Helper', '(.literal ⟨1, by decide⟩)', '(.literal ⟨7, by decide⟩)',
    ['literal', 1], ['literal', 7], (b, x) => { b[3][1][2] = x; }],
]) {
  const dir = file(label);
  mkdirSync(dir);
  const changed = load(doc);
  edit(changed.aeneas_payload_records.functions[index].body, after);
  save(join(dir, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, index, oldTerm, newTerm,
    JSON.stringify(before), JSON.stringify(after));
  const coherent = withoutSourceProofs(forged);
  const bytes = save(join(dir, 'Coherent.lean'), coherent);
  requireClosedCompletion(kernel('bytes-' + label, bytes), coherent, label, count, 'callee-only');
  for (const [key, text, claim] of [['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches']]) {
    const path = save(join(dir, key + '.lean'), text);
    falseClaim(kernel(key + label, path), key + label, path, claim);
  }
}

const manifest = save(file('selection.json'), {roots, exports: [{name: entry, function: 0}],
  boundary: 'checked_rust_scalars', source_artifacts: artifacts});
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
assert.doesNotMatch(read(js), /\bimport\b/);
const nominal = 'Aeneas payload output disagrees with Rust signature or nominal layout';
const stale = 'Aeneas source artifact byte binding mismatch';
const unsafe = 'payload requires safe monomorphic Rust value calls';
function changeRust(name, change) {
  return (d, s, label) => {
    const input = JSON.parse(s.source_artifacts.llbc);
    const items = llbcDecls(input.translated.fun_decls).filter(d =>
      d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident[0] === name);
    assert.equal(items.length, 1);
    change(items[0]);
    const replacement = save(file(label + '.llbc'), input);
    s.source_artifacts.llbc = read(replacement);
    d.source_target.llbc_sha256 = hash(replacement);
    d.source_target.llbc_bytes = Buffer.byteLength(s.source_artifacts.llbc);
  };
}
const view = 'expected an exhaustive observation of a fresh payload field';
const changes = [
  ['missing-helper', d => { d.functions.pop(); }, bad],
  ['unbound', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['wrong-lean', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ['wrong-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, stale],
  ['wrong-selector', (_, s) => { s.exports[0].function = 1; }, nominal],
  ['wrong-callee', d => { d.functions[0].body[2][1] = d.functions[1].name = 'AuditSource.other'; }, nominal],
  ['foreign-callee', d => { d.functions[0].body[2][1] = d.functions[1].name = 'Other.shape'; }, 'expected a single top-level extraction namespace'],
  ['unknown-argument', d => { d.functions[0].body[2][2][1][1] = 9; }, 'unknown parameter'],
  ...observe ? [
    ['wrong-observer', d => { d.functions[0].body[3][3][1] = 'AuditSource.tag'; }, view],
    ['other-local', d => { d.functions[0].body[3][1][3][3][1] = 1; }, view],
    ['wrong-slot', d => { d.functions[0].body[3][1][2] = 1; }, view],
    ['other-input', d => { d.functions[0].body[3][3][2][0][2] = 0; }, view],
    ['not-exhaustive', d => { d.functions[0].body[3][2][2][2] = ['ret', ['param', 0]]; }, view],
    ['out-of-order', d => { d.functions[2].body[2][1][2] = 2; }, view],
    ['cross-variant', d => { d.functions[2].body[3][1][1] = 2; }, view],
    ['other-operand', d => { d.functions[2].body[3][1] = ['literal', 0]; }, view],
    ['wrong-loan', changeRust('size', d => { d.signature.inputs[0].Untagged.Ref[0].Var.Free = 1; }),
      'invalid payload parameter region'],
    ['by-value', changeRust('size', d => {
      d.signature.inputs[0] = d.signature.inputs[0].Untagged.Ref[1];
      d.generics.regions = [];
    }), nominal],
    ['unsafe-read', changeRust('size', d => { d.signature.is_unsafe = true; }), unsafe],
  ] : [],
  ['wrong-binder', d => { d.functions[observe ? 1 : 0].body[3][1][2][1][1] = 1; }, bad],
  ['other-field', d => { d.records[4].fields[1].name = 'other'; }, nominal],
  ['other-record', d => { d.records[4].name = 'AuditSource.Other'; }, nominal],
  ['other-sum', d => { for (const t of d.records.slice(0, 4)) t.name = t.name.replace('Shape', 'Other'); }, nominal],
  ['other-variant', d => { d.records[0].fields[0].name = 'Other'; d.records[1].name = 'AuditSource.Shape.Other'; }, nominal],
  ['slot-as-result', d => { d.records[4].fields[1].ty.record = 1; }, bad],
  ['duplicate-value', d => {
    d.records[4].fields[0].ty = {record:0};
    d.functions[observe ? 1 : 0].body[3][1][2][0] = ['local',0];
  }, bad],
  ['wrong-child', d => { d.records[0].fields[1].ty.option.record = 1; }, 'invalid functional payload layout'],
  ['private-position', d => { d.records[2].fields[1].name = 'h'; }, 'expected positional payload field'],
  ['hidden-root', changeRust(entry, d => { d.item_meta.attr_info.public = false; }), 'expected a unique public monomorphic payload root'],
  ['unsafe-root', changeRust(entry, d => { d.signature.is_unsafe = true; }), unsafe],
  ['unsafe-helper', changeRust('shape', d => { d.signature.is_unsafe = true; }), unsafe],
  ['wrong-argument-type', changeRust('shape', d => { d.signature.inputs[1].Untagged.Scalar = 'Bool'; }), nominal],
  ['ordinary', () => {}, 'Aeneas scalar JSON: unknown field `aeneas_payload_records`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 25'],
];
for (const [name, edit, message] of changes) {
  const u = load(doc), s = load(manifest), dest = file(name + '.mjs');
  edit(u.aeneas_payload_records, s, name);
  absent(pair(dest));
  const args = ['aeneas', save(file(name + '.json'), JSON.stringify(u)),
    save(file(name + '-spec.json'), s), dest, ...name === 'ordinary' ? [] : [mode]];
  refusal(f.invoke(name, emit, args), name, 'scalar unit refused: ' + message, pair(dest));
}

const bindings = save(file('bindings.json'), {owned_collections: false, export_only: names});
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/payload_enum_native.rs'), '-o', native]);
const lines = inputs.map(args => entry + ' ' + args.join(' ')).join('\n') + '\n';
const rows = f.run('rows', native, [], lines);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Payload.llbc', 'Payload.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas payload', entry, f.receipt.result);
