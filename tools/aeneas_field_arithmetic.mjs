import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {checkOffsetClaim} from './aeneas_offset_claim.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {checkRecordModule} from './aeneas_record_claim.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {check, names, lateInvalid} from './aeneas_field_arithmetic_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Fields', 'FieldsSource', join(root, 'tools/aeneas_field_arithmetic.rs'));
const {artifacts, header, llbc, flags} = target64(f, file, 'Fields');
const roots = names.map(name => 'FieldsSource.' + name);
const mode = '--live-products';
f.run('export', 'lean', f.exportArgs('Fields', roots, 'unit', flags));
const doc = file('unit.json');
assert.deepEqual(load(doc).source_target, header);
checkOffsetClaim(f, file, names, 'live record arithmetic', doc => doc, file('unit.olean'));
// Keep the changed field type-correct and its serialized byte claim consistent.
// Its source theorem must fail even though the callee-only certificate checks.
{
  const wrong = file('field-change');
  mkdirSync(wrong);
  const changed = load(doc), term = changed.functions[2].body[2];
  assert.deepEqual(term, ['field', 0, 0, ['param', 1]]);
  term[2] = 1;
  save(join(wrong, 'unit.json'), JSON.stringify(changed));
  const forged = mutateProgramCertificate(read(file('unit.lean')), 2,
    '(.field 0 0 (.param 1))', '(.field 0 1 (.param 1))',
    '["field",0,0,["param",1]]', '["field",0,1,["param",1]]');
  const coherent = withoutSourceProofs(forged);
  const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
  requireClosedCompletion(kernel('field-coherent', save(join(wrong, 'Coherent.lean'), coherent)),
    coherent, 'coherent field mutation', names.length, 'callee-only');
  const path = save(join(wrong, 'Forged.lean'), forged);
  falseClaim(kernel('field-forged', path), 'field-forged', path, 'source_eq2');
  const stale = save(join(wrong, 'Stale.lean'), read(file('unit.lean')));
  falseClaim(kernel('field-stale', stale), 'field-stale', stale, 'json_matches');
}
const selection = {roots, exports: [4, 3, 2, 1, 0].map(i => ({name: names[i], function: i})),
  boundary: 'checked_rust_scalars', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));

checkRecordModule(f, out, names, selection, 'AllFields', ['across']);

const bad = 'expected matching checked u32 operands and live record reads';
for (const [name, edit, message = bad] of [
  ['wrong-root', (_, s) => s.roots.reverse(), 'expected closed source-bound record arithmetic'],
  ['duplicate', (_, s) => { s.exports[0].function = 0; }],
  ['omitted', (_, s) => s.exports.pop()],
  ['wrong-op', u => { u.functions[0].body[0] = 'add'; }],
  ['order', u => { const b = u.functions[0].body; [b[1], b[2]] = [b[2], b[1]]; }],
  ['repeated', u => { u.functions[0].body[2][2] = 0; }],
  ['field', u => { u.functions[2].body[2][2] = 1; }],
  ['argument', u => { u.functions[2].body[2][3][1] = 0; }],
  ['offset', u => { u.functions[1].body[2][1] = 2; }],
  ['nominal', u => { u.records[0].name = 'FieldsSource.Other'; }],
  ['layout', u => { u.records[0].fields.reverse(); }],
  ['missing', (_, s) => { delete s.source_artifacts; }, 'expected a read-only functional record decision tree'],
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
  join(root, 'tools/aeneas_field_arithmetic_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(f.receipt.result, {valid: 105, invalid: 34, histories: 5, cuts: 65});
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
lateInvalid(await moduleAt(js), false);
lateInvalid(await moduleAt(legacy), true);
f.receipt.stricterLateRefusals = 3;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Combined.lean', 'Fields.llbc', 'Fields.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas live record arithmetic', f.receipt.result);
