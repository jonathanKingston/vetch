import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkOffsetClaim} from './aeneas_offset_claim.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_mixed_reads_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Mixed', 'MixedSource', join(root, 'tools/cli_equivalence/mixed_reads.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Mixed');
const roots = names.map(name => 'MixedSource.' + name);
const mode = '--mixed-vector-reads';
const mixed = 'expected independent vector reads and checked scalar offsets';
const readError = 'expected a closed live vector read with a checked u32 selector';
for (const [label, subset, flag, message] of [
  ['vector-only', [roots[0]], mode, mixed],
  ['scalar-only', [roots[1]], mode, mixed],
  ['unmixed', roots, '--live-vector-reads', readError],
]) {
  const result = f.invoke(label, 'lean', f.exportArgs('Mixed', subset, label, [...flags, flag]));
  f.refused(result, message, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Mixed', roots, 'unit', [...flags, mode]));
const doc = file('unit.json');
assert.deepEqual(load(doc).mixed_aeneas_index.source_target, header);
checkOffsetClaim(f, file, names, 'mixed vector reads', doc => doc.mixed_aeneas_index);
const selection = {roots, exports: [3, 2, 1, 0].map(i => ({name: names[i], function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
// Keep the original source, and separately rebind a changed Rust witness.
// Both changes must fail even when the new documents are well-typed.
const offsetShape = 'expected a checked u32 offset';
const offsetError = 'Aeneas checked offset disagrees with its Rust declaration';
const vectorError = 'Aeneas vector read disagrees with its Rust declaration';
function changeRust(name, change) {
  return (u, manifest, label) => {
    const input = JSON.parse(manifest.source_artifacts.llbc);
    const [decl] = llbcDecls(input.translated.fun_decls).filter(d =>
      d?.item_meta.is_local && d.item_meta.name.Untagged.elem.Ident[0] === name);
    change(decl);
    const changed = save(file(label + '.llbc'), input);
    manifest.source_artifacts.llbc = read(changed);
    u.source_target.llbc_sha256 = hash(changed);
    u.source_target.llbc_bytes = Buffer.byteLength(manifest.source_artifacts.llbc);
  };
}
for (const [name, edit, message] of [
  ['new-constant', u => { u.functions[1].body[2][1] = 2; }, offsetError],
  ['swap-operation', u => { u.functions[1].body[0] = 'sub'; }, offsetError],
  ['fixed-index', u => {
    u.functions[0].parameters.pop();
    u.functions[0].body = ['vector_index', 'u32', ['param', 0], ['cast', 'usize', ['literal', 0]]];
  }, vectorError],
  ['private-offset', changeRust('minus', d => { d.item_meta.attr_info.public = false; }),
    'expected an unhosted word vector root'],
  ['unsafe-offset', changeRust('plus', d => { d.signature.is_unsafe = true; }), offsetError],
  ['different-copy', changeRust('plus', d => {
    const body = d.body.Structured.body.statements;
    const [op] = body.filter(stmt => stmt.kind.Assign?.[1]?.BinaryOp);
    const role = op.kind.Assign[1].BinaryOp[1].Copy[1].Untagged.kind.TraitImpl;
    assert(Number.isSafeInteger(role.id));
    role.id += 1;
  }), offsetError],
  ['private-vector', changeRust('at', d => { d.item_meta.attr_info.public = false; }),
    'expected an unhosted word vector root'],
  ['wrong-root', (_, s) => s.roots.reverse(), readError],
  ['duplicate', (_, s) => { s.exports[0].function = 0; }, 'expected an unhosted word vector root'],
  ['omitted', (_, s) => s.exports.pop(), 'expected an unhosted word vector root'],
  ['operator', u => { u.functions[1].body[0] = 'mul'; }, offsetShape],
  ['selector', u => { u.functions[1].body[1][1] = 1; }, offsetShape],
  ['width-mismatch', (u, _) => { u.source_target.pointer_bytes = 4; },
    'Aeneas pointer admission requires explicit matching 64-bit source and Lean widths'],
  ['missing', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['stale-source-binding', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
]) {
  const u = load(doc), s = load(manifest), failed = file(name + '.mjs');
  edit(u.mixed_aeneas_index, s, name);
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
  '--cfg', 'mixed_reads_oracle', join(root, 'tools/cli_equivalence/mixed_reads.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Mixed.llbc', 'Mixed.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas mixed vector reads', f.receipt.result);
