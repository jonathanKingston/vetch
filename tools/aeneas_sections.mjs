import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {createHash} from 'node:crypto';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, refusal, root, save} from './cli_parity/checks.mjs';
import {checkRecordModule} from './aeneas_record_claim.mjs';
import {checkProductClaim} from './aeneas_product_claim.mjs';
import {check, names} from './aeneas_sections_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Sections', 'SectionsSource', join(root, 'tools/aeneas_sections.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Sections');
const roots = names.map(n => 'SectionsSource.' + n);
const mode = '--mixed-products';
f.run('export', 'lean', f.exportArgs('Sections', roots, 'unit', flags));
const doc = file('unit.json');
assert.deepEqual(load(doc).source_target, header);
checkProductClaim(f, file, names.length, 'mixed product module', 1, fn => {
  assert.deepEqual(fn.body[2], ['field', 0, 0, ['param', 1]]);
  fn.body[2][3][1] = 0;
}, ['(.param 1)', '(.param 0)', '["param",1]', '["param",0]']);
const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
checkRecordModule(f, out, names, selection, 'AllSections', ['one', 'difference']);
const bad = 'expected closed read and update roots over one flat product';
const spec = 'expected one ordered scalar export per mixed product root';
const read = 'expected matching checked u32 operands and live record reads';
const loan = 'expected a closed scalar field update';
function changeLoan(u, s) {
  const src = JSON.parse(s.source_artifacts.llbc);
  const edit = llbcDecls(src.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === 'flip');
  edit.signature.inputs[0].Untagged.Ref[2] = 'Shared';
  const bytes = JSON.stringify(src);
  s.source_artifacts.llbc = bytes;
  u.source_target.llbc_bytes = Buffer.byteLength(bytes);
  u.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
}
for (const [name, change, message = bad] of [
  ['omitted', (_, s) => { s.exports.pop(); }, spec],
  ['swapped', (_, s) => { s.exports.reverse(); }, spec],
  ['collision', (_, s) => { s.exports[1].name = s.exports[0].name; }, spec],
  ['wrong-namespace', (u, s) => { u.functions[0].name = s.roots[0] = 'Other.flip'; }],
  ['wrong-root', (_, s) => { s.roots.reverse(); }],
  ['wrong-profile', (_, s) => { s.boundary = 'checked_rust_text'; }, spec],
  ['wrong-receiver', u => { u.functions[1].body[2][3][1] = 0; }, read],
  ['wrong-operation', u => { u.functions[3].body[0] = 'add'; }, read],
  ['wrong-borrow', changeLoan, loan],
  ['wrong-layout', u => { u.records[0].fields[0].name = 'renamed'; },
    'functional product does not match the original Rust record'],
  ['unchanged', u => { const b = u.functions[0].body[1][2]; b[1] = b[1][1]; },
    'expected one nested word update or a sibling copy and replacement'],
  ['no-writes', (u, s) => {
    u.functions = [u.functions[1], u.functions[3]];
    s.roots = u.functions.map(f => f.name);
    s.exports.length = 2;
  }],
  ['stale', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
]) {
  const u = load(doc), s = load(manifest), dest = file(name + '.mjs');
  change(u, s);
  absent(pair(dest));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(u)),
    save(file(name + '-spec.json'), s), dest, mode]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(dest));
}
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_sections_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Combined.lean', 'Sections.llbc', 'Sections.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas mixed product sections', f.receipt.result);
