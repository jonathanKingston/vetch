import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {createHash} from 'node:crypto';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {checkProductClaim} from './aeneas_product_claim.mjs';
import {check, lateInvalid, names} from './aeneas_owned_projection_cases.mjs';

assert.equal(process.argv.length, 6);
const [stage, bundle, bin, out] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
const rust = join(root, 'tools/llbc_app_drop_witness_fixture.rs');
f.receipt.extraction = f.extract('Projection', 'Projected', rust);
const {artifacts, header, llbc, flags} = target64(f, file, 'Projection');
const roots = names.map(n => 'Projected.' + n);
const decoders = ['--private-product-results', '--private-vector-parameters',
  '--private-enum-parameters', '--private-optional-u32'];
const doc = file('unit.json');
f.run('export', 'lean', f.exportArgs('Projection', roots, 'unit', [...flags, ...decoders]));
assert.deepEqual(load(doc).private_aeneas_result.source_target, header);
checkProductClaim(f, file, names.length, 'owned record projection', 0, fn => {
  assert.deepEqual(fn.body, ['ret', ['field', 1, 1, ['field', 0, 0, ['param', 0]]]]);
  fn.body[1][2] = 0;
}, ['.field 1 1', '.field 1 0', '["field",1,1,', '["field",1,0,'], 'private_aeneas_result');
const selection = {roots, exports: names.map((name, i) => ({name, function: i})),
  boundary: 'checked_rust_text', source_artifacts: artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
const mode = '--owned-projections';
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, mode]);
}
matchPair(js, file('repeat.mjs'));
const bad = 'expected a terminal owned record projection or release';
const layout = 'owned projection layout disagrees with its Rust source';
const drop = 'consumption requires an exact record projection and generated release';
const target = 'Aeneas source artifact byte binding mismatch';
const boundary = 'expected each named projection at its original text boundary';
function rebind(u, s, bytes) {
  s.source_artifacts.llbc = bytes;
  u.source_target.llbc_bytes = Buffer.byteLength(bytes);
  u.source_target.llbc_sha256 = createHash('sha256').update(bytes).digest('hex');
}
function changeSource(change) {
  return (u, s) => {
    const src = JSON.parse(s.source_artifacts.llbc);
    const steps = name => llbcDecls(src.translated.fun_decls).find(d => d?.item_meta.name.Untagged.elem.Ident?.[0] === name)
      .body.Structured.body.statements;
    change(steps(names[0]), steps(names[1]), src.translated);
    rebind(u, s, JSON.stringify(src));
  };
}
const destructor = file('WithDrop.llbc');
f.run('user-destructor', join(bundle, 'charon'), ['rustc', '--preset=aeneas', '--sysroot=default',
  '--no-dedup-serialized-ast', '--dest-file=' + destructor, '--', '--crate-name=projection',
  '--crate-type=lib', '--edition=2024', '--cfg', 'user_listener_drop', '-C', 'overflow-checks=on', rust]);
const schema = 'target enum differs from its original checked discriminants';
const rows = [
  ['root-slot', (_, s) => { s.exports[0].function = 1; }, boundary],
  ['renamed', (_, s) => { s.exports[0].name = 'other'; }, boundary],
  ['boundary', (_, s) => { s.boundary = 'checked_rust_scalars'; }, boundary],
  ['wrong-type', u => { u.functions[0].result = 'unit'; }, bad],
  ['receiver', u => { u.functions[0].body[1][1] = 0; }, bad],
  ['field', u => { u.functions[0].body[1][2] = 0; }, bad],
  ['argument', u => { u.functions[0].body[1][3][3][1] = 1; }, bad],
  ['retire-effect', u => { u.functions[1].body = ['ret', ['param', 0]]; }, bad],
  ['wrong-owner', u => {
    // This is still a typed u32 projection. Only the Rust input identifies
    // which product was consumed and which field the call actually read.
    u.functions[0].parameters = [{record: 2}];
    u.functions[0].body = ['ret', ['field', 2, 0, ['param', 0]]];
    u.functions[1].parameters = [{record: 0}];
  }, 'functional projection disagrees with the original owned place'],
  ['wrong-nominal', u => { u.records[2].name = 'Projected.Other'; }, layout],
  ['row-label', u => { u.records[3].fields[0].name = 'handle'; }, layout],
  ['payload', u => { u.records[0].fields[1].ty = {option: 'u32'}; }, layout],
  ['vector', u => { u.records[0].fields[2].ty.vector.record = 2; }, layout],
  ['enum', u => { u.enums[0].discriminants[1] = 7; }, schema],
  ['enum-name', u => { u.enums[0].name = 'Projected.Other'; }, layout],
  ['stale', (_, s) => { s.source_artifacts.llbc += ' '; }, target],
  ['source', (_, s) => { s.source_artifacts.lean_module += ' '; }, target],
  ['wrong-retirement', changeSource(steps => { steps[3].kind.StorageDead = 0; }), drop],
  ['missing', changeSource(steps => { steps.splice(2, 1); }), drop],
  ['wrong-kind', changeSource(steps => { steps[2].kind.Drop.kind = 'Precise'; }), drop],
  ['unwind', changeSource(steps => { steps[2].kind.Drop.on_unwind.statements[1].kind = 'Return'; }), drop],
  ['extra-effect', changeSource(steps => { steps.splice(2, 0, steps[1]); }), drop],
  ['wrong-glue', changeSource((steps, other) => { steps[2].kind.Drop.fn_ptr = other[2].kind.Drop.fn_ptr; }),
    'wire release requires exact generated drop instantiation'],
  ['user-drop', (u, s) => rebind(u, s, read(destructor)),
    'trait/destructor implementations on admitted records require separate lowering'],
];
for (const [name, change, message] of rows) {
  const u = load(doc), s = load(manifest), dest = file(name + '.mjs');
  change(u.private_aeneas_result, s);
  absent(pair(dest));
  const result = f.invoke(name, emit, ['aeneas', save(file(name + '.json'), JSON.stringify(u)),
    save(file(name + '-spec.json'), s), dest, mode]);
  refusal(result, name, 'scalar unit refused: ' + message, pair(dest));
}
const privateError = 'Aeneas scalar JSON: unknown field `private_aeneas_result`, expected one of ' +
  '`version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 24';
const plain = save(file('plain.json'), JSON.stringify(load(doc).private_aeneas_result));
for (const [label, input, flags, reason] of [
  ['ordinary', doc, [], privateError],
  ['writable', doc, ['--live-record-updates'], privateError],
  ['plain', plain, [mode],
    'owned projection evidence: unknown field `version`, expected `private_aeneas_result` at line 1 column 10'],
]) {
  const target = file(label + '.mjs');
  absent(pair(target));
  refusal(f.invoke(label, emit, ['aeneas', input, manifest, target, ...flags]),
    label, 'scalar unit refused: ' + reason, pair(target));
}
const bindings = save(file('bindings.json'), {owned_collections: true});
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_owned_projection_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
const api = await moduleAt(js), reference = await moduleAt(legacy);
f.receipt.result = check(api, results);
assert.deepEqual(check(reference, results), f.receipt.result);
lateInvalid(api, false);
lateInvalid(reference, true);
f.receipt.stricterLateRefusals = 3;
f.receipt.refusals = rows.length + 3;
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Projection.llbc', 'Projection.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'rows.stdout',
  'WithDrop.llbc', 'selection.json'].map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas terminal projection', f.receipt.result, f.receipt.refusals, 'refusals');
