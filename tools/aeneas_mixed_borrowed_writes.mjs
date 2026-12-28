// An unchanged two-root module from the original multi-export inventory.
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
import {check, expected, lateInvalid, names} from './aeneas_mixed_borrowed_writes_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const rust = join(root, 'tools/cli_equivalence/mixed_borrowed_writes.rs');
assert.equal(hash(rust), '1837c9e65c0c2eea0fc1badf4db23906d6f7bda130d2ddd63d47aef0a86eca0c');
f.receipt.extraction = f.extract('Writes', 'WriteSource', rust, false, 'example');
const {artifacts, header, llbc, flags} = target64(f, file, 'Writes');
const roots = names.map(name => 'WriteSource.' + name);
const mode = '--mixed-borrowed-writes';
const mixed = 'expected independent borrowed vector pushes and record field copies';
const args = (subset, stem) => f.exportArgs('Writes', subset, stem, [...flags, mode]);
for (const [label, subset] of [['PushAlone', [roots[0]]], ['CopyAlone', [roots[1]]]]) {
  f.refused(f.invoke(label, 'lean', args(subset, label)), mixed, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', args(roots, 'unit'));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const {mixed_aeneas_borrowed_writes: unit} = load(doc);
assert.deepEqual(unit.source_target, header);
assert.deepEqual(unit.functions.map(x => x.name), roots);
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
requireClosedCompletion(kernel('positive', cert), proof, 'mixed receiver claims', names.length);
// Only the append has a capacity premise. The record update must be
// proved independently for every pair of input records.
const claims = [...proof.matchAll(/^theorem source_eq(\d+) ([\s\S]*?)(?=^#print axioms)/gm)];
assert.deepEqual(claims.map(m => m[1]), ['0', '1']);
assert.match(claims[0][2], /\(capacity : p0.val.length \+ 1 ≤ 4294967295\)/);
assert.doesNotMatch(claims[1][2], /capacity|room0/);

// Change the appended value or copy from the destination itself. Check
// exact bytes and both callees before testing each false source claim.
for (const [index, label, term, replacement, edit] of [
  [0, 'Push', '(.boolean false)', ['boolean', false], (body, value) => { body[3] = value; }],
  [1, 'Copy', '(.param 0)', ['param', 0], (body, value) => { body[1][2][0][3] = value; }],
]) {
  const wrong = file(label);
  mkdirSync(wrong);
  const changed = load(doc);
  edit(changed.mixed_aeneas_borrowed_writes.functions[index].body, replacement);
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(proof, index, '(.param 1)', term,
    '["param",1]', JSON.stringify(replacement));
  const coherent = withoutSourceProofs(forged);
  const bytes = save(join(wrong, 'Coherent.lean'), coherent);
  requireClosedCompletion(kernel('bytes-' + label, bytes), coherent, label, names.length, 'callee-only');
  for (const [key, text, claim] of [['Forged', forged, 'source_eq' + index], ['Stale', proof, 'json_matches']]) {
    const path = save(join(wrong, key + '.lean'), text);
    falseClaim(kernel(key + label, path), key + label, path, claim);
  }
}

const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const spec = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, spec, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
assert.doesNotMatch(read(js), /\bimport\b/);

function changeRust(name, change) {
  return (doc, s, label) => {
    const input = JSON.parse(s.source_artifacts.llbc);
    const items = llbcDecls(input.translated.fun_decls).filter(d =>
      d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident[0] === name);
    assert.equal(items.length, 1);
    change(items[0]);
    const replacement = save(file(label + '.llbc'), input);
    s.source_artifacts.llbc = read(replacement);
    doc.source_target.llbc_sha256 = hash(replacement);
    doc.source_target.llbc_bytes = Buffer.byteLength(s.source_artifacts.llbc);
  };
}
const order = 'expected ordered borrowed vector and record exports';
const vector = 'expected an unhosted word vector root';
const receiver = 'expected a closed word vector receiver';
const field = 'expected a closed scalar field update';
const schema = 'functional product does not match the original Rust record';
const binding = 'Aeneas source artifact byte binding mismatch';
const body = 'expected closed live vector transfers or push chains';
const changes = [
  ['wrong-mode', () => {}, 'expected independent Rust Result matches and indexed word reads', '--mixed-result-reads'],
  ['wrong-envelope', () => {}, 'expected live vector updates and independent checked scalar offsets', '--mixed-vector-updates'],
  ['swapped-roots', (_, s) => s.roots.reverse(), body],
  ['wrong-owner', (d, s) => { d.functions[1].name = s.roots[1] = 'Other.addr'; }, 'expected a single top-level extraction namespace'],
  ['duplicate-slot', (_, s) => { s.exports[1].function = 0; }, order],
  ['duplicate-name', (_, s) => { s.exports[1].name = s.exports[0].name; }, order],
  ['omitted', (_, s) => s.exports.pop(), vector],
  ['unbound', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['stale-lean', (_, s) => { s.source_artifacts.lean_module += ' '; }, binding],
  ['stale-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, binding],
  ['bad-width', d => { d.source_target.pointer_bytes = 4; }, 'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['bad-target', d => { d.source_target.target_key += '-other'; }, 'Aeneas source target identity/width mismatch'],
  ['changed-layout', d => { d.records[0].fields[0].name = 'changed'; }, schema],
  ['wrong-nominal', d => { d.records[0].name = 'WriteSource.Other'; }, schema],
  ['edited-push', d => { d.functions[0].body[3] = ['boolean', false]; }, body],
  ['edited-source', d => { d.functions[1].body[1][2][0][3] = ['param', 0]; }, mixed],
  ['second-copy', d => { d.functions[1].body[1][2][1][3] = ['param', 1]; }, mixed],
  ['wrong-field', d => { d.functions[1].body[1][2][0][3] = ['param', 0]; d.functions[1].body[1][2][1][3] = ['param', 1]; }, mixed],
  ['wrong-boundary', (_, s) => { s.boundary = 'checked_rust_options'; }, vector],
  ['copy-only', (d, s) => {
    d.functions.shift(); s.roots.shift(); s.exports.shift(); s.exports[0].function = 0;
  }, mixed],
  ['push-only', (d, s) => { d.functions.pop(); s.roots.pop(); s.exports.pop(); }, mixed],
  ['hidden-push', changeRust('put', d => { d.item_meta.attr_info.public = false; }), vector],
  ['hidden-copy', changeRust('addr', d => { d.item_meta.attr_info.public = false; }), field],
  ['unsafe-push', changeRust('put', d => { d.signature.is_unsafe = true; }), receiver],
  ['unsafe-copy', changeRust('addr', d => { d.signature.is_unsafe = true; }), field],
  ['shared-push', changeRust('put', d => { d.signature.inputs[0].Untagged.Ref[2] = 'Shared'; }), receiver],
  ['shared-copy', changeRust('addr', d => { d.signature.inputs[0].Untagged.Ref[2] = 'Shared'; }), field],
  ['mutable-source', changeRust('addr', d => { d.signature.inputs[1].Untagged.Ref[2] = 'Mut'; }), field],
  ['same-region', changeRust('addr', d => { d.signature.inputs[1].Untagged.Ref[0].Var.Free = 0; }), field],
];
for (const [name, edit, message, flag = mode] of changes) {
  const d = load(doc), s = load(spec), rejected = file(name + '.mjs');
  edit(d.mixed_aeneas_borrowed_writes, s, name);
  absent(pair(rejected));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(d)),
    save(file(name + '-spec.json'), s), rejected, flag]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(rejected));
}

const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/cli_equivalence/mixed_borrowed_writes_native.rs'), '-o', native]);
const rows = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
lateInvalid(await moduleAt(js), false);
lateInvalid(await moduleAt(legacy), true);
f.receipt.stricterLateRefusals = 3;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Writes.llbc', 'Writes.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas independent borrowed pushes and copies', f.receipt.result);
