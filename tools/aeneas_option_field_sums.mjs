import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {names, check, expected, lateInvalid} from './aeneas_option_field_sums_cases.mjs';

assert.equal(process.argv.length,7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = s => join(out, s);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
const source = read(join(root,'tools/cli_equivalence/inventory/modules.jsonl')).trimEnd()
  .split('\n').map(line => JSON.parse(line)).filter(row => row.name === 'mix_complex_build_complex_one');
assert.equal(source.length,1);
const sample = save(file('sample.rs'),source[0].rust);
f.receipt.extraction = f.extract('SampleModule','SampleSource',sample);
const {artifacts, header, llbc, flags} = target64(f, file, 'SampleModule');
const roots = names.map(name => 'SampleSource.' + name), flag = '--record-options';
const plain = f.invoke('plain','lean',f.exportArgs('SampleModule',roots,'plain',flags));
f.refused(plain,'unsupported option payload type','uncaught exception: ','plain',['.json','.lean']);
f.run('export','lean',f.exportArgs('SampleModule',roots,'unit',[...flags,flag]));
const doc = file('unit.json'), cert = file('unit.lean');
const unit = load(doc).live_aeneas_record_options;
assert.deepEqual(unit.source_target,header);
assert.deepEqual(unit.functions.map(fn => fn.name),roots);
const proof = read(cert);
const kernel = (label, path) => f.invoke(label,'lean',[...f.kernel,path]);
const diagnostic = requireClosedCompletion(kernel('positive',cert),proof,'optional output and field sum',2);
assert.equal(diagnostic.split("'AeneasCallsArtifact.optional_record_match0' depends on axioms:").length,2);
{
  // Replacing the second receiver with the first preserves its type.
  // Repair the byte proofs before requiring a failure in the source proof.
  const dir = file('wrong');
  mkdirSync(dir);
  const before = '["field",0,0,["param",1]]', after = '["field",0,0,["param",0]]';
  assert.equal(read(doc).split(before).length,2);
  save(join(dir,'unit.json'),read(doc).replace(before,after));
  const wrong = mutateProgramCertificate(proof,1,
    '(.field 0 0 (.param 1))','(.field 0 0 (.param 0))',before,after);
  const coherent = withoutSourceProofs(wrong);
  requireClosedCompletion(kernel('coherent',save(join(dir,'Bytes.lean'),coherent)),
    coherent,'consistent changed field bytes',2,'callee-only');
  const changed = save(join(dir,'Changed.lean'),wrong);
  falseClaim(kernel('forged',changed),'wrong receiver',changed,'source_eq1');
  const stale = save(join(dir,'Stale.lean'),proof);
  falseClaim(kernel('stale',stale),'stale receiver document',stale,'json_matches');
}
const selection = {roots, exports:names.map((name,i) => ({name,function:i})),
  boundary:'checked_rust_scalars', source_artifacts:artifacts};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, flag]);
}
matchPair(js, file('repeat.mjs'));
assert.doesNotMatch(read(js), /\bimport\b/);
const mismatch = 'Aeneas optional record disagrees with the checked Rust caller';
const readError = 'expected matching checked u32 operands and live record reads';
const invalid = 'expected a direct optional field read or fresh conditional record';
const stale = 'Aeneas source artifact byte binding mismatch';
const edits = [
  ['ordinary', () => {}, 'Aeneas scalar JSON: unknown field ' +
    '`live_aeneas_record_options`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column 29'],
  ['no-evidence', (_, s) => { delete s.source_artifacts; }, 'pointer-aware Aeneas requires source_artifacts'],
  ['wrong-lean', (_, s) => { s.source_artifacts.lean_module += ' '; }, stale],
  ['wrong-llbc', (_, s) => { s.source_artifacts.llbc += ' '; }, stale],
  ['wrong-order', (_, s) => s.exports.reverse(), mismatch],
  ['omitted', (_, s) => s.exports.pop(), mismatch],
  ['roots', (_, s) => s.roots.reverse(), invalid],
  ['missing-option', (u,s) => { u.functions.shift(); s.roots.shift(); s.exports.shift(); s.exports[0].function = 0; }, mismatch],
  ['wrong-nominal', u => { u.records[0].name = 'Other.Sample'; }, mismatch],
  ['wrong-field', u => { u.records[0].fields[0].name = 'other'; }, mismatch],
  ['wrong-op', u => { u.functions[1].body[0] = 'sub'; }, readError],
  ['repeated-receiver', u => { u.functions[1].body[2] = u.functions[1].body[1]; }, readError],
  ['swap-reads', u => { const b = u.functions[1].body; [b[1],b[2]] = [b[2],b[1]]; }, readError],
  ['condition', u => { const b = u.functions[0].body; [b[2],b[3]] = [b[3],b[2]]; }, mismatch],
  ['wrong-flag', u => { u.functions[0].body[2][1][3][2][1] = ['boolean',false]; }, mismatch],
  ['unused', u => u.functions.push(u.functions[1]), invalid],
];
for (const [label, edit, error] of edits) {
  const u = load(doc), s = load(manifest), bad = file(label + '.mjs');
  edit(u.live_aeneas_record_options, s);
  absent(pair(bad));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), JSON.stringify(u)),
    save(file(label + '-spec.json'), s), bad, ...label === 'ordinary' ? [] : [flag]]);
  refusal(result, label, 'scalar unit refused: ' + error, pair(bad));
}

// Retain the original module inventory profile and its full public surface.
const bindings = save(file('bindings.json'), {owned_collections:true});
copyFileSync(runtime, file('scalar.mjs'));
assert.equal(hash(runtime), hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy', legacyReference(bin), [llbc, legacy, bindings]);
const native = file('native');
const harness = file('native.rs');
copyFileSync(join(root,'tools/aeneas_option_field_sums_native.rs'),harness);
f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',harness,'-o',native]);
const rows = f.run('rows',native,[]);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(f.receipt.result, expected);
assert.deepEqual(check(await moduleAt(legacy), rows), expected);
lateInvalid(await moduleAt(js), false);
lateInvalid(await moduleAt(legacy), true);
f.receipt.stricterLateRefusals = 3;
f.receipt.hashes = Object.fromEntries(['unit.json','unit.lean','SampleModule.llbc','SampleModule.lean',
  'aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts','selection.json','bindings.json','scalar.mjs','rows.stdout']
  .map(name => [name,hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas optional records and live sums', f.receipt.result);
