// Read a nested sum and call its borrowed child helper.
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
import {names, inputs, check, expected, lateInvalid} from './aeneas_nested_reads_cases.mjs';

const [entry] = names, count = 2;
assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2, 7).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const rust = join(root, 'tools/payload_enum.rs');
f.receipt.extraction = f.extract('Payload', 'AuditSource', rust, false, 'payload_enum');
const {artifacts, header, llbc, flags} = target64(f, file, 'Payload');
const roots = ['AuditSource.' + entry], mode = '--nested-payload-reads';
f.run('export', 'lean', f.exportArgs('Payload', roots, 'unit', [...flags, mode]));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const {aeneas_nested_reads: unit} = load(doc);
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(x => x.name), [...roots, 'AuditSource.size']);
assert.deepEqual(unit.functions.map(x => x.parameters[0].record), [0, 4]);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, entry, count);

// Forge the nullary case in the caller, then in the helper. First prove
// all bytes and callee lookups still agree with each edited document.
for (const [index, label] of ['Caller', 'Helper'].entries()) {
  const dir = file(label);
  mkdirSync(dir);
  const changed = load(doc);
  const [from, to] = index === 0 ? [5, 6] : [0, 2];
  const arm = changed.aeneas_nested_reads.functions[index].body[2][2][3];
  assert.deepEqual(arm, ['ret', ['literal', from]]);
  arm[1][1] = to;
  save(join(dir, 'unit.json'), JSON.stringify(changed));
  const term = n => '(.literal ⟨' + n + ', by decide⟩)';
  const json = n => JSON.stringify(['literal', n]);
  const forged = mutateProgramCertificate(proof, index, term(from), term(to), json(from), json(to));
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
const mismatch = 'functional read disagrees with original payload observations';
const readError = 'expected a closed nested payload read matching the Rust source';
const controls = [
  ['wrong-target', d => { d.source_target.llbc_sha256 = '0'.repeat(64); }, stale],
  ['wrong-source', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ['unused-helper', d => { d.functions.push({...d.functions[1],name:'AuditSource.ghost'}); }, bad],
  ['wrong-slot', d => { d.records[4].fields[1].ty.option.record = 5; }, bad],
  ['wrong-label', d => { d.records[2].fields[0].name = 'light'; }, bad],
  ['recursive', d => { d.records[1].fields[0].ty.record = 0; }, bad],
  ['too-deep', d => { d.records[5].fields[0].ty = {record:8}; }, bad],
  ['renamed-child', d => {
    for (const r of d.records.slice(8)) r.name = r.name.replace('Light', 'Other');
  }, readError],
  ['renamed-arm', d => {
    d.records[8].fields[0].name = 'Other';
    d.records[9].name = 'AuditSource.Light.Other';
  }, nominal],
  ['hidden', changeRust('score', fn => { fn.item_meta.attr_info.public = false; }),
    'expected a unique public monomorphic payload root'],
  ['unsafe-root', changeRust('score', fn => { fn.signature.is_unsafe = true; }), unsafe],
  ['unsafe-helper', changeRust('size', fn => { fn.signature.is_unsafe = true; }), unsafe],
  ['caller-constant', d => { d.functions[0].body[2][2][3][1][1] = 6; }, mismatch],
  ['helper-constant', d => { d.functions[1].body[2][2][3][1][1] = 2; }, mismatch],
  ['helper-overflow', d => { d.functions[1].body[3][0] = 'sub'; }, mismatch],
  ['reversed-reads', d => {
    const sum=d.functions[1].body[2][3];
    [sum[1],sum[2]]=[sum[2],sum[1]];
  }, mismatch],
  ['duplicated-field', d => { d.functions[1].body[2][3][2][2]=0; }, mismatch],
  ['lost-flag-read', d => {
    const guard=d.functions[0].body[3][3];
    guard[3]=guard[3][3];
  }, mismatch],
  ['changed-pattern', d => { d.functions[0].body[3][2][3][1][2][1]=8; }, mismatch],
  ['wrong-capture', d => {
    const fallback=d.functions[0].body[3][2][3][3][3];
    const empty=d.functions[0].body[3][2][2][3][3];
    fallback[2]=empty[2];
  }, readError],
  ['wrong-ordinal', d => { d.functions[0].body[3][1][2]=1; }, 'functional projection nominal type mismatch'],
  ['root-shift', (_,s) => { s.exports[0].function=1; }, readError],
  ['ordinary', () => {}, 'Aeneas scalar JSON: unknown field `aeneas_nested_reads`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 22'],
];
for (const [name, edit, message] of controls) {
  const u = load(doc), s = load(manifest), dest = file(name + '.mjs');
  edit(u.aeneas_nested_reads, s, name);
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
lateInvalid(await moduleAt(js),false);
lateInvalid(await moduleAt(legacy),true);
f.receipt.stricterLateRefusals = 3;
f.receipt.refusals = controls.length;
f.receipt.complete = true;
f.save();
console.log('Aeneas nested payload', entry, f.receipt.result, f.receipt.refusals, 'refusals');
