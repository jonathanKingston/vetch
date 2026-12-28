// The conversion and its Result stay private to the original scalar roots.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireEnumCompletion} from './aeneas_enum_checks.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names} from './aeneas_enum_results_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Conversions', 'Conversions', join(root, 'tools/try_from_enum.rs'));
const flag = '--enum-results';
const roots = names.map(name => 'Conversions.' + name);
const helper = ty => 'Conversions.' + ty + '.Insts.CoreConvertTryFromU32Tuple.try_from';
const invalid = 'expected scalar observers of internal enum Results';
const nominal = 'wrong nominal enum Result';
for (const [label, selected, flags, diagnostic] of [
  ['ordinary', roots, [], 'unsupported functional type: Aeneas.Std.core.result.Result Conversions.Mode Unit'],
  ['public', [helper('Mode')], [flag], invalid],
  ['error-helper', [...roots, 'Conversions.check_rejection'], [flag], invalid],
]) {
  const result = f.invoke(label, 'lean', f.exportArgs('Conversions', selected, label, flags));
  f.refused(result, diagnostic, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Conversions', roots, 'unit', [flag]));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc).aeneas_enum_results;
assert.deepEqual(unit.functions.map(fn => fn.name),
  [...roots, helper('Mode'), helper('Remapped'), 'Conversions.check_rejection']);
assert.deepEqual(unit.enums, [
  {name:'Conversions.Mode', discriminants:[8, 0, 4294967295]},
  {name:'Conversions.Remapped', discriminants:[8, 0]},
]);
for (const [id, layout] of unit.enums.entries()) {
  const observer = unit.functions[id], conversion = unit.functions[id + roots.length];
  assert.deepEqual(observer.body.slice(0, 3),
    ['bind', {enum_result:id}, ['call', conversion.name, [['param',0]]]]);
  assert.deepEqual(observer.body[3].slice(0, 4),
    ['match_enum_result', id, layout.discriminants, ['local',0]]);
  assert.deepEqual(observer.body[3][4].slice(0, 3), ['match_enum',id,['local',1]]);
  assert.deepEqual(conversion.result, {enum_result:id});
}
// Inputs 8 and 0 are deliberately mapped to the other constructor.
// Rejecting any other input still has to execute the assertion helper.
const remap = unit.functions[3].body;
assert.deepEqual(remap[2], ['ret',['enum_result_ok',1,['enum_literal',1,0]]]);
assert.deepEqual(remap[3][2], ['ret',['enum_result_ok',1,['enum_literal',1,8]]]);
assert.deepEqual(remap[3][3], ['bind','unit',['call','Conversions.check_rejection',[['param',0]]],
  ['ret',['enum_result_err',1]]]);

const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
function complete(label, path, document, kind) {
  const result = kernel(label, path);
  requireEnumCompletion(result, read(path), document, label, kind);
  const ledgers = [...result.stdout.matchAll(/^'AeneasCallsArtifact\.(enum_(?:result_)?match\d+)' /gm)];
  assert.deepEqual(ledgers.map(m => m[1]).sort(), ['enum_match0','enum_match1','enum_result_match0','enum_result_match1']);
  for (const [, axioms] of result.stdout.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(', ').every(name => ['propext', 'Classical.choice', 'Quot.sound'].includes(name)));
}
complete('positive', cert, unit, 'whole');

// Keep the callee and byte witnesses coherent while changing the return
// value to another inhabitant of the same enum. Only the source can refute it.
const wrong = file('wrong');
mkdirSync(wrong);
const before = '["enum_literal",0,4294967295]', after = '["enum_literal",0,8]';
assert.equal(read(doc).split(before).length, 2);
const changed = save(join(wrong, 'unit.json'), read(doc).replace(before, after));
const forged = mutateProgramCertificate(proof, 2,
  '.enumLiteral 0 ⟨4294967295,', '.enumLiteral 0 ⟨8,', before, after);
complete('coherent', save(join(wrong, 'Coherent.lean'), withoutSourceProofs(forged)),
  load(changed).aeneas_enum_results, 'callee-only');
const path = save(join(wrong, 'Forged.lean'), forged);
falseClaim(kernel('Forged', path), 'changed enum constructor', path, 'source_eq2');
const stale = save(join(wrong, 'Stale.lean'), proof);
falseClaim(kernel('Stale', stale), 'stale enum Result bytes', stale, 'json_matches');

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary: 'checked_rust_scalars'};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
const plain = file('plain.mjs');
absent(pair(plain));
refusal(f.invoke('plain', emit, ['aeneas', doc, manifest, plain]), 'plain',
  'scalar unit refused: Aeneas scalar JSON: unknown field `aeneas_enum_results`, expected one of ' +
  '`version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 22',
  pair(plain));
for (const [label, edit, diagnostic] of [
  ['bind', f => { f[0].body[1].enum_result = 1; }, nominal],
  ['layout', f => { f[0].body[3][1] = 1; }, nominal],
  ['subject', f => { f[0].body[3][3] = ['param',0]; }, invalid],
  ['capture', f => { f[0].body[3][4][2] = ['local',0]; }, invalid],
  ['tags', f => { f[0].body[3][2].reverse(); }, 'enum Result tag inventory mismatch'],
  ['constructor', f => { f[2].body[2][1][2][1] = 1; }, nominal],
  ['unknown', f => { f[2].body[2][1][2][2] = 7; }, nominal],
  ['duplicate', f => { f[0].body[3][4][3][0][0] = 0; }, 'duplicate Aeneas enum match tag'],
  ['missing', f => { f[0].body[3][4][3].pop(); }, 'nonexhaustive Aeneas enum match'],
  ['escape', f => { f[0].result = {enum_result:0}; }, invalid],
  ['orphan', f => { f[3].body[3][3] = ['ret',['enum_result_err',1]]; },
    'unexpected or unreachable enum Result helper'],
]) {
  const corrupt = load(doc), dest = file(label + '.mjs');
  edit(corrupt.aeneas_enum_results.functions);
  absent(pair(dest));
  const r = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), corrupt), manifest, dest, flag]);
  refusal(r, label, 'scalar unit refused: ' + diagnostic, pair(dest));
}
for (const [label, data, spec, diagnostic] of [
  ['private', {private_aeneas_result:unit}, selection, invalid],
  ['unwrapped', unit, selection, invalid],
  ['reselect', load(doc), {...selection, exports:[{name:'convert',function:2}]},
    'enum Result observers require ordered roots with a checked scalar boundary'],
]) {
  const dest = file(label + '.mjs');
  absent(pair(dest));
  const r = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), data),
    save(file(label + '.spec.json'), spec), dest, flag]);
  refusal(r, label, 'scalar unit refused: ' + diagnostic, pair(dest));
}
const bindings = save(file('bindings.json'), {export_only: names});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
f.run('legacy', legacyReference(bin), [file('Conversions.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024', '-Dwarnings', '-C', 'overflow-checks=on',
  join(root, 'tools/aeneas_enum_results_native.rs'), '-o', native]);
const results = f.run('rows', native, []);
f.receipt.result = check(await moduleAt(js), results);
assert.deepEqual(check(await moduleAt(legacy), results), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json', 'unit.lean', 'Conversions.llbc', 'Conversions.lean',
  'aeneas.mjs', 'aeneas.d.mts', 'legacy.mjs', 'legacy.d.mts', 'bindings.json', 'scalar.mjs', 'rows.stdout']
  .map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas enum Result observers', f.receipt.result);
