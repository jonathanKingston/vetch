import assert from 'node:assert/strict';
import {checkRecordModule} from './aeneas_record_claim.mjs';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkOffsetClaim} from './aeneas_offset_claim.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {check, names} from './aeneas_field_paths_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Paths', 'PathsSource', join(root, 'tools/aeneas_field_paths.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Paths');
const roots = names.map(name => 'PathsSource.' + name);
const mode = '--live-products';
f.run('export', 'lean', f.exportArgs('Paths', roots, 'unit', flags));
const doc = file('unit.json');
assert.deepEqual(load(doc).source_target, header);
checkOffsetClaim(f, file, names, 'live field paths', doc => doc, file('unit.olean'));
// Change the first Group projection to its sibling. Keep the Pixel type and byte claim consistent.
// Its source theorem must fail even though the callee-only certificate checks.
{
  const wrong = file('field-change');
  mkdirSync(wrong);
  const changed = load(doc), term = changed.functions[2].body[1][3];
  assert.deepEqual(term, ['field', 1, 0, ['param', 0]]);
  term[2] = 1;
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(read(file('unit.lean')), 2,
    '(.field 1 0 (.param 0))', '(.field 1 1 (.param 0))',
    '["field",1,0,["param",0]]', '["field",1,1,["param",0]]');
  const coherent = withoutSourceProofs(forged);
  const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
  requireClosedCompletion(kernel('field-coherent', save(join(wrong, 'Coherent.lean'), coherent)),
    coherent, 'coherent field mutation', names.length, 'callee-only');
  const path = save(join(wrong, 'Forged.lean'), forged);
  falseClaim(kernel('field-forged', path), 'field-forged', path, 'source_eq2');
  const stale = save(join(wrong, 'Stale.lean'), read(file('unit.lean')));
  falseClaim(kernel('field-stale', stale), 'field-stale', stale, 'json_matches');
}
const selection = {roots, exports: names.map((name, functionId) => ({name, function: functionId})).reverse(),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
checkRecordModule(f, out, names, selection, 'AllPaths', []);

const bad = 'expected matching checked u32 operands and live record reads';
const nested = 'expected matching nested word projections in source order';
for (const [name, edit, message = bad] of [
  ['swapped-branches', u => { const b = u.functions[0].body; [b[2], b[3]] = [b[3], b[2]]; }],
  ['ignored-condition', u => { const f = u.functions[0]; f.body = f.body[2]; }],
  ['repeated-parent', u => { u.functions[2].body[2][3][2] = 0; }, nested],
  ['opposite-leaf', u => { u.functions[3].body[1][2] = 0; }, nested],
  ['different-operation', u => { u.functions[2].body[0] = 'sub'; }, nested],
  ['different-type', u => { u.records[1].name = 'PathsSource.Other'; }],
  ['false-schema', u => { u.records[0].fields[0].name = 'different'; }],
  ['missing-source', (_, s) => { delete s.source_artifacts; }, 'expected a read-only functional record decision tree'],
  ['different-source', (_, s) => { s.source_artifacts.lean_module += ' '; }, 'Aeneas source artifact byte binding mismatch'],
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
  join(root, 'tools/aeneas_field_paths_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(f.receipt.result, {valid:105, invalid:21, histories:6, cuts:194});
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json','unit.lean','Combined.lean','Paths.llbc','Paths.lean',
  'aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts','selection.json','bindings.json','scalar.mjs','rows.stdout']
  .map(name => [name,hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas field paths', f.receipt.result);
