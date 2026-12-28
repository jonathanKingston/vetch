import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkOffsetClaim} from './aeneas_offset_claim.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {createHash} from 'node:crypto';
import {checkStoreReads} from './aeneas_store_pairs.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireLeanSuccess} from './lean_rejection.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {byValue, check, names, lateInvalid} from './aeneas_field_stores_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Stores', 'StoresSource', join(root, 'tools/aeneas_field_stores.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Stores');
const roots = names.map(name => 'StoresSource.' + name);
const mode = '--live-record-updates';
f.run('export', 'lean', f.exportArgs('Stores', roots, 'unit', flags));
const doc = file('unit.json');
assert.deepEqual(load(doc).source_target, header);
checkOffsetClaim(f, file, names, 'live field stores', doc => doc, file('unit.olean'));
// Keep the changed field type-correct and its serialized byte claim consistent.
// Its source theorem must fail even though the callee-only certificate checks.
{
  const wrong = file('field-change');
  mkdirSync(wrong);
  const changed = load(doc), term = changed.functions[0].body[1][2][1];
  assert.deepEqual(term, ['field', 0, 0, ['param', 0]]);
  term[2] = 1;
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(read(file('unit.lean')), 0,
    '(.field 0 0 (.param 0))', '(.field 0 1 (.param 0))',
    '["field",0,0,["param",0]]', '["field",0,1,["param",0]]');
  const coherent = withoutSourceProofs(forged);
  const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
  requireClosedCompletion(kernel('field-coherent', save(join(wrong, 'Coherent.lean'), coherent)),
    coherent, 'coherent field mutation', names.length, 'callee-only');
  const path = save(join(wrong, 'Forged.lean'), forged);
  falseClaim(kernel('field-forged', path), 'field-forged', path, 'source_eq0');
}
const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));

// Prove the module consumed by the browser, including the scalar companion.
// The per-export compact certificates run separately on different bytes.
{
  const proof = file('Combined.lean');
  const selected = selection.exports.map(e => e.name);
  const driver = f.invoke('combined-driver', 'lean', [...f.kernel, '--run',
    join(root, 'proof/ValidateAeneasJsMain.lean'), '--direct-kernel', 'AllStores', proof, 'unit',
    'unit.lean', 'unit.json', 'selection.json', 'aeneas.mjs', 'aeneas.mjs', js, 'aeneas.mjs']);
  requireLeanSuccess(driver, 'combined module',
    'Aeneas exports certified: ' + names.length + ' (' + selected.join(', ') + '); not certified: 0.');
  const text = read(proof);
  const claims = names.flatMap((name, i) => ['e' + i + '_' + name + '_agrees', 'e' + i + '_' + name + '_rejects']);
  claims.push('e' + names.indexOf('copy_tag') + '_copy_tag_shared');
  for (const claim of ['bytes_match0', 'parses', 'fns_ok', ...claims])
    assert(text.includes('theorem ' + claim + ' '), claim);
  // Use the same single-threaded kernel budget as certify_aeneas_units.py
  // for this seven-export JS module. Source and callee checks keep their own.
  const flags = f.kernel.map(arg => arg === '-M4096' ? '-M8192' : arg);
  const kernel = (label, path) => f.invoke(label, 'lean', [...flags, path], undefined, out, 300_000);
  const positive = kernel('combined-kernel', proof);
  for (const claim of claims)
    requireLeanSuccess(positive, 'combined module', "'AllStores." + claim + "' depends on axioms:");
  const dir = file('staleJs');
  mkdirSync(dir);
  save(join(dir, 'aeneas.mjs'), read(js) + ' ');
  const stale = save(join(dir, 'Combined.lean'), text);
  falseClaim(kernel('combined-stale', stale), 'stale module', stale, 'bytes_match0');
}

// Opposite stores and a fresh value all reconstruct the same fields.
// Only the two checked writable loans may be published as edits.
const freshRoots = ['StoresSource.fresh'];
f.run('export-fresh', 'lean', f.exportArgs('Stores', freshRoots, 'owned', flags));
const ownedProof = file('owned.lean');
requireClosedCompletion(f.invoke('owned-proof', 'lean', [...f.kernel, ownedProof]),
  read(ownedProof), 'owned product control', 1);
const owned = load(file('owned.json')), unit = load(doc);
assert.deepEqual(owned.source_target, header);
assert.deepEqual(unit.functions[0].body, unit.functions[5].body);
assert.deepEqual(unit.functions[0].body, owned.functions[0].body);
const ownedSpec = save(file('owned-spec.json'), {...selection, roots: freshRoots,
  exports: [{name: 'fresh', function: 0}]});
const refused = file('owned.mjs');
absent(pair(refused));
refusal(f.invoke('owned-as-writable', emit, ['aeneas', file('owned.json'), ownedSpec, refused, mode]),
  'owned-as-writable', 'scalar unit refused: dispatch prefix requires an exact closed product nominal', pair(refused));
const bad = 'expected one nested word update or a sibling copy and replacement';
const schema = 'functional product does not match the original Rust record';
const loan = 'expected a closed scalar field update';
const order = 'flat update disagrees with the original borrow, reads or writes';
// The same pure return can come from an ignored receiver or from a
// setter followed by a read. Require the actual schedule in the latter.
const ignoredRoots = ['StoresSource.ignore'];
f.run('export-ignored', 'lean', f.exportArgs('Stores', ignoredRoots, 'ignored', flags));
const ignoredProof = file('ignored.lean');
requireClosedCompletion(f.invoke('ignored-proof', 'lean', [...f.kernel, ignoredProof]),
  read(ignoredProof), 'ignored receiver control', 1);
const ignored = load(file('ignored.json'));
assert.deepEqual(ignored.source_target, header);
assert.deepEqual(ignored.functions[0].body, unit.functions[6].body);
const ignoredSpec = save(file('ignored-spec.json'), {...selection, roots: ignoredRoots,
  exports: [{name: 'ignore', function: 0}]});
const noEdit = file('ignored.mjs');
absent(pair(noEdit));
refusal(f.invoke('ignored-as-reload', emit, ['aeneas', file('ignored.json'), ignoredSpec, noEdit, mode]),
  'ignored-as-reload', 'scalar unit refused: ' + loan, pair(noEdit));
const transfer = ['StoresSource.identity'];
f.run('export-transfer', 'lean', f.exportArgs('Stores', transfer, 'transfer', flags));
const transferProof = file('transfer.lean');
requireClosedCompletion(f.invoke('transfer-proof', 'lean', [...f.kernel, transferProof]),
  read(transferProof), 'direct record transfer', 1);
const pass = load(file('transfer.json'));
assert.deepEqual(pass.source_target, header);
assert.deepEqual(pass.functions[0].body, ['ret', ['param', 0]]);
const transferSpec = save(file('transfer-spec.json'), {...selection, roots: transfer,
  exports: [{name: 'identity', function: 0}]});
// Only the original by-value bodies can take the read-only path. The
// certified per-function bytes come from a separate fresh extraction.
for (const [name, body, spec] of [['fresh', 'owned', ownedSpec], ['ignore', 'ignored', ignoredSpec],
  ['identity', 'transfer', transferSpec]]) {
  const js = file(name + '-aeneas.mjs');
  absent(pair(js));
  f.run(name + '-read', emit, ['aeneas', file(body + '.json'), spec, js, '--live-products']);
  const bindings = save(file(name + '-bindings.json'), {owned_collections: true, export_only: [name]});
  f.run(name + '-reference', legacyReference(bin), [llbc, file(name + '-legacy.mjs'), bindings]);
}
// Neither a mutating loan nor a by-value setter followed by a reload is
// interchangeable with the apparently identical pure result above.
for (const [index, diagnostic] of [[0, 'unsupported payload type'], [5, 'unsupported payload type'],
  [6, 'payload requires local destination']]) {
  const name = names[index], body = unit.functions[index];
  const failed = file(name + '-as-pure.mjs');
  const input = save(file(name + '-as-pure.json'), {...unit, functions: [body], records: [unit.records[0]]});
  const manifest = save(file(name + '-as-pure-spec.json'), {...selection,
    roots: [body.name], exports: [{name, function: 0}]});
  absent(pair(failed));
  refusal(f.invoke(name + '-as-pure', emit, ['aeneas', input, manifest, failed, '--live-products']),
    name + '-as-pure', 'scalar unit refused: ' + diagnostic, pair(failed));
}
function forged(change) {
  return (u, s) => {
    const src = JSON.parse(s.source_artifacts.llbc);
    change(name => llbcDecls(src.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === name));
    const bytes = JSON.stringify(src);
    s.source_artifacts.llbc = bytes;
    u.source_target.llbc_bytes = Buffer.byteLength(bytes);
    u.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
  };
}
// Equal field values do not grant the right to return the caller's object.
// Rebind any changed LLBC bytes. A Copy on a non-Copy type and a
// malformed lifetime must fail even before comparing the return roles.
const differentRole = 'expected matching checked u32 operands and live record reads';
for (const [label, body, spec, change, diagnostic = differentRole] of [
  ['copy-as-move', pass, transferSpec, forged(get => {
    const operand = get('identity').body.Structured.body.statements[1].kind.Assign[1].Use;
    assert.equal(operand[0].Move.kind.Local, 1);
    operand[0] = {Copy: [operand[0].Move, null]};
  }), 'copy of non-Copy payload'],
  ['wrong-end', pass, transferSpec, forged(get => {
    const dead = get('identity').body.Structured.body.statements[2].kind;
    assert.equal(dead.StorageDead, 1);
    dead.StorageDead = 0;
  }), 'unsupported payload effect, lifetime or cleanup'],
  ['rebuild-as-move', owned, ownedSpec, u => { u.functions[0].body = ['ret', ['param', 0]]; }],
  ['move-as-rebuild', pass, transferSpec, u => { u.functions[0].body = owned.functions[0].body; }],
]) {
  const input = structuredClone(body), selection = load(spec), js = file(label + '.mjs');
  change(input, selection);
  absent(pair(js));
  refusal(f.invoke(label, emit, ['aeneas', save(file(label + '.json'), JSON.stringify(input)),
    save(file(label + '-spec.json'), selection), js, '--live-products']), label,
    'scalar unit refused: ' + diagnostic, pair(js));
}
for (const [name, edit, message = bad] of [
  ['omitted', (_, s) => s.exports.pop(), 'expected one scalar-boundary export per mutable product root'],
  ['wrong-role', (_, s) => { s.exports[0].function = 1; }, 'expected one scalar-boundary export per mutable product root'],
  ['field-name', u => { u.records[1].fields[0].name = 'other'; }, schema],
  ['nominal', u => { u.records[1].name = 'StoresSource.Other'; }, schema],
  ['wrong-kind', u => { u.records[1].fields[1].ty = 'u32'; }],
  ['one-write', u => { u.functions[0].body[1][2][1][2] = 1; }],
  ['wrong-source', u => { u.functions[4].body[1][2][0][3][1] = 0; }],
  ['extra-store', u => { u.functions[4].body[1][2][1][3][1] = 1; }],
  ['changed-target', u => { u.functions[2].body[1][2] = [['field', 0, 0, ['param', 0]], ['param', 1]]; }, order],
  ['wrong-offset', u => { u.functions[1].body[2][1] = 2; }, 'expected an independent checked u32 offset beside a mutable record'],
  ['wrong-reload-result', u => { u.functions[6].body[1] = ['field', 0, 0, ['param', 0]]; }],
  ['reload-read-sibling', forged(get => {
    const steps = get('reload').body.Structured.body.statements;
    const load = steps.find(s => s.kind?.Assign?.[0]?.kind?.Local === 0);
    const field = load.kind.Assign[1].Use[0].Copy[0].kind.Projection[1].Field;
    assert.deepEqual(field, [null, 0]);
    field[1] = 1;
  }), order],
  ['reload-immutable', forged(get => {
    get('reload').body.Structured.locals.locals[1].mutable = false;
  }), loan],
  ['wrong-receiver', forged(get => { get('exchange').signature.inputs[0].Untagged.Ref[2] = 'Shared'; }), loan],
  ['wrong-binder', forged(get => { get('flip').generics.regions[0].late_bound = false; }), loan],
  ['writable-source', forged(get => { get('copy_tag').signature.inputs[1].Untagged.Ref[2] = 'Mut'; }), loan],
  ['private-export', forged(get => { get('put').item_meta.attr_info.public = false; }), loan],
  ['missing-store', forged(get => {
    const statements = get('exchange').body.Structured.body.statements;
    const i = statements.findIndex(s => s.kind?.Assign?.[0]?.kind?.Projection);
    assert(i >= 0);
    statements.splice(i, 1);
  }), order],
  ['stale-source-binding', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['stale-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, 'Aeneas source artifact byte binding mismatch'],
]) {
  const u = load(doc), s = load(manifest), failed = file(name + '.mjs');
  edit(u, s);
  absent(pair(failed));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(u)),
    save(file(name + '-spec.json'), s), failed, mode]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(failed));
}
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
// Only the reference emitter imports the checked scalar runtime.
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
assert.doesNotMatch(read(js), /\bimport\b/);
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_field_stores_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
lateInvalid(await moduleAt(js), false);
lateInvalid(await moduleAt(legacy), true);
f.receipt.stricterLateRefusals = 3;
for (const name of ['fresh', 'ignore', 'identity']) {
  const count = byValue(await moduleAt(file(name + '-aeneas.mjs')), name);
  assert.equal(count, byValue(await moduleAt(file(name + '-legacy.mjs')), name));
}
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Combined.lean', 'owned.json', 'owned.lean', 'ignored.json', 'ignored.lean', 'Stores.llbc', 'Stores.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout',
  'transfer.json', 'transfer.lean',
  ...['fresh', 'ignore', 'identity'].flatMap(name => [name + '-bindings.json',
    ...['legacy', 'aeneas'].flatMap(kind => [name + '-' + kind + '.mjs', name + '-' + kind + '.d.mts'])])]
  .map(name => [name, hash(file(name))]));
checkStoreReads(out, stage, process.env);
f.receipt.complete = true;
f.save();
console.log('Aeneas live field stores', f.receipt.result);
