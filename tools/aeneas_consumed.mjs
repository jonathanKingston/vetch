import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {createHash} from 'node:crypto';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, refusal, root, save} from './cli_parity/checks.mjs';
import {checkProductClaim} from './aeneas_product_claim.mjs';
import {check, names} from './aeneas_consumed_cases.mjs';

assert.equal(process.argv.length, 6);
const [stage, bundle, bin, out] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Consumed', 'ConsumedSource', join(root, 'tools/llbc_app_drop_witness_fixture.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Consumed');
const roots = names.map(n => 'ConsumedSource.' + n);
const mode = '--live-record-updates';
f.run('export', 'lean', f.exportArgs('Consumed', roots, 'unit', flags));
const doc = file('unit.json');
assert.deepEqual(load(doc).source_target, header);
checkProductClaim(f, file, names.length, 'owned product consumption', 0, fn => {
  assert.deepEqual(fn.body, ['ret', ['unit']]);
  fn.body[1] = ['param', 0];
}, ['.unit', '(.param 0)', '["unit"]', '["param",0]']);
const selection = {roots, exports: [{name: names[0], function: 0}],
  boundary: 'checked_rust_text', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
const bad = 'consumption requires an exact record projection and generated release';
const schema = 'functional product does not match the original Rust record';
const glue = 'wire release requires exact generated drop instantiation';
function editSource(change) {
  return (u, s) => {
    const src = JSON.parse(s.source_artifacts.llbc);
    const body = name => llbcDecls(src.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === name)
      .body.Structured.body.statements;
    const steps = body(names[0]), drop = steps[2].kind.Drop;
    change({steps, drop, other: body('consume')});
    const bytes = JSON.stringify(src);
    s.source_artifacts.llbc = bytes;
    u.source_target.llbc_bytes = Buffer.byteLength(bytes);
    u.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
  };
}
for (const [name, change, message = bad] of [
  ['wrong-nominal', u => { u.records[0].name = 'ConsumedSource.Other'; }, schema],
  ['wrong-field', u => { u.records[0].fields[0].name = 'count'; }, schema],
  ['wrong-glue', editSource(({drop, other}) => { drop.fn_ptr = other[2].kind.Drop.fn_ptr; }), glue],
  ['missing', editSource(({steps}) => { steps.splice(2, 1); })],
  ['wrong-place', editSource(({drop}) => { drop.place.kind.Local = 0; })],
  ['wrong-retirement', editSource(({steps}) => { steps[3].kind.StorageDead = 0; })],
  ['wrong-kind', editSource(({drop}) => { drop.kind = 'Precise'; })],
  ['wrong-unwind', editSource(({drop}) => { drop.on_unwind.statements[1].kind = 'Return'; })],
  ['duplicate-id', editSource(({drop, steps}) => { drop.on_unwind.statements[1].id = steps[0].id; })],
  ['extra-effect', editSource(({steps}) => { steps.splice(2, 0, steps[1]); })],
  ['stale', (_, s) => { s.source_artifacts.llbc += ' '; }, 'Aeneas source artifact byte binding mismatch'],
  ['bad-boundary', (_, s) => { s.boundary = 'checked_rust_scalars'; },
    'expected one nested word update or a sibling copy and replacement'],
]) {
  const u = load(doc), s = load(manifest), dest = file(name + '.mjs');
  change(u, s);
  absent(pair(dest));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(u)),
    save(file(name + '-spec.json'), s), dest, mode]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(dest));
}
const bindings = save(file('bindings.json'), {owned_collections: true, export_only: names});
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_consumed_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Consumed.llbc', 'Consumed.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas owned record drop', f.receipt.result);
