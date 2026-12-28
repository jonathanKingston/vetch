// Check the caller and each nested constructor against its own source.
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
import {check, names, inputs, expected} from './aeneas_nested_outputs_cases.mjs';

const [entry] = names, count = 3;
assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2, 7).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const rust = join(root, 'tools/payload_enum.rs');
f.receipt.extraction = f.extract('Payload', 'AuditSource', rust, false, 'payload_enum');
const {artifacts, header, llbc, flags} = target64(f, file, 'Payload');
const roots = ['AuditSource.' + entry], mode = '--nested-payload-outputs';
for (const [label, targets, extra, message] of [
  ['flat-output', roots, '--payload-outputs', 'expected Boolean or u32 payload fields'],
  ['flat-child', ['AuditSource.shape'], mode, 'expected a nested constructor with scalar payload helpers'],
]) {
  const args = f.exportArgs('Payload', targets, label, [...flags, extra]);
  f.refused(f.invoke(label, 'lean', args), message, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Payload', roots, 'unit', [...flags, mode]));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const {aeneas_nested_payloads: unit} = load(doc);
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(x => x.name), [...roots, 'AuditSource.shape', 'AuditSource.light']);
assert.deepEqual(unit.functions.map(x => x.result.record), [0, 4, 8]);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, entry, count);

// Change the second matching arm of each declaration in isolation. Keep
// the callee and byte witnesses coherent before checking the false claim.
for (const [index, label] of ['Caller', 'Shape', 'Light'].entries()) {
  const dir = file(label);
  mkdirSync(dir);
  const changed = load(doc);
  const branch = changed.aeneas_nested_payloads.functions[index].body[3];
  assert.deepEqual(branch[1][2], ['literal', 1]);
  branch[1][2] = ['literal', 7];
  save(join(dir, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, index, '(.literal ⟨1, by decide⟩)',
    '(.literal ⟨7, by decide⟩)', '["literal",1]', '["literal",7]');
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
const bad = 'expected a closed nested payload constructor';
const nominal = 'nested payload disagrees with Rust signature or nominal layout';
const stale = 'Aeneas source artifact byte binding mismatch';
const unsafe = 'payload requires safe monomorphic Rust value calls';
function changeRust(name, edit) {
  return (d, s, label) => {
    const source = JSON.parse(s.source_artifacts.llbc);
    const matches = llbcDecls(source.translated.fun_decls).filter(fn =>
      fn?.item_meta.is_local && fn.item_meta.name.Untagged.elem.Ident?.[0] === name);
    assert.equal(matches.length, 1);
    edit(matches[0]);
    const replacement = save(file(label + '.llbc'), source);
    s.source_artifacts.llbc = read(replacement);
    d.source_target.llbc_sha256 = hash(replacement);
    d.source_target.llbc_bytes = Buffer.byteLength(s.source_artifacts.llbc);
  };
}
const controls = [
  ['wrong-target', d => { d.source_target.llbc_sha256 = '0'.repeat(64); }, stale],
  ['wrong-source', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ['reversed-helpers', d => { d.functions.push(d.functions.splice(1, 1)[0]); }, bad],
  ['unused-helper', d => { d.functions.push({...d.functions[2], name:'AuditSource.ghost'}); }, bad],
  ['renamed-helper', d => {
    d.functions[2].name = 'AuditSource.ghost';
    d.functions[0].body[3][2][2][1] = 'AuditSource.ghost';
  }, nominal],
  ['wrong-child', d => { d.records[1].fields[0].ty.record = 8; }, bad],
  ['wrong-slot', d => { d.records[4].fields[1].ty.option.record = 5; }, bad],
  ['wrong-label', d => { d.records[2].fields[0].name = 'light'; }, bad],
  ['recursive', d => { d.records[1].fields[0].ty.record = 0; }, bad],
  ['too-deep', d => { d.records[5].fields[0].ty = {record: 8}; }, bad],
  ['missing-row', d => { d.records.pop(); }, bad],
  ['two-active', d => { d.functions[0].body[2][3][1][2][2] = ['some', ['record', 3, []]]; }, bad],
  ['no-active', d => { d.functions[0].body[3][3][1][2][2] = ['none', {record: 3}]; }, bad],
  ['lost-binding', d => { d.functions[0].body[2][3][1][2][0][1][2][0] = ['param', 0]; }, bad],
  ['renamed-child', d => {
    for (const r of d.records.slice(8)) r.name = r.name.replace('Light', 'Other');
  }, nominal],
  ['renamed-arm', d => {
    d.records[8].fields[0].name = 'Other';
    d.records[9].name = 'AuditSource.Light.Other';
  }, nominal],
  ['hidden', changeRust('event', fn => { fn.item_meta.attr_info.public = false; }),
    'expected a unique public monomorphic payload root'],
  ['unsafe-root', changeRust('event', fn => { fn.signature.is_unsafe = true; }), unsafe],
  ['unsafe-payload', changeRust('shape', fn => { fn.signature.is_unsafe = true; }), unsafe],
  ['unsafe-fieldless', changeRust('light', fn => { fn.signature.is_unsafe = true; }), unsafe],
  ['wrong-parameter', changeRust('shape', fn => { fn.signature.inputs[1].Untagged.Scalar = 'Bool'; }), nominal],
  ['ordinary', () => {}, 'Aeneas scalar JSON: unknown field `aeneas_nested_payloads`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 25'],
];
for (const [name, edit, message] of controls) {
  const u = load(doc), s = load(manifest), dest = file(name + '.mjs');
  edit(u.aeneas_nested_payloads, s, name);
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
f.receipt.refusals = controls.length + 2;
f.receipt.complete = true;
f.save();
console.log('Aeneas nested payload', entry, f.receipt.result, f.receipt.refusals, 'refusals');
