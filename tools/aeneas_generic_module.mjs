// One extraction, one checked first-order document and one public module.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {falseClaim, mutateProgramCertificate, withoutSourceProofs} from './aeneas_certificate.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
import {check, names, input} from './aeneas_generic_module_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = p => join(out, p);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean: 'lean', integrated: true});
f.receipt.extraction = f.extract('Generics', 'AuditSource', join(root, 'tools/generics.rs'));
const roots = names.map(name => 'AuditSource.' + name);
const mode = ['--generic-module'];
const kernel = (label, path) => f.invoke(label, 'lean', [...f.kernel, path]);
for (const [label, flags, diagnostic] of [
  ['ordinary', [], 'unsupported or erased nominal functional type: Aeneas.Std.I32'],
  ['instances', ['--closed-instances'], 'instance declaration is outside selected source: Aeneas.Std.U32'],
]) {
  const result = f.invoke(label, 'lean', f.exportArgs('Generics', roots, label, flags));
  f.refused(result, diagnostic, 'uncaught exception: ', file(label), ['.json', '.lean']);
}
f.run('export', 'lean', f.exportArgs('Generics', roots, 'unit', mode));
const doc = file('unit.json'), cert = file('unit.lean'), proof = read(cert);
const unit = load(doc);
assert.equal(unit.functions.length, 22);
assert.deepEqual(unit.functions.slice(0, roots.length).map(fn => fn.name), roots);
assert.deepEqual(unit.records.map(r => r.name), ['AuditSource.Square','AuditSource.Rect','AuditSource.Pair']);
assert.deepEqual(unit.records[2].fields, [{name:'left',ty:'i32'},{name:'right',ty:'i32'}]);
const product = names.indexOf('make_pair');
assert.deepEqual(unit.functions[product].body, ['ret',['record',2,[['param',0],['param',1]]]]);
requireClosedCompletion(kernel('positive', cert), proof, 'whole generic module', 22);

// Alter the signed record at its actual nonzero index. The mutated
// certificate must first finish its independent callee and byte checks.
const wrong = file('wrong');
mkdirSync(wrong);
const altered = load(doc);
altered.functions[product].body[1][2][0][1] = 1;
save(join(wrong, 'unit.json'), JSON.stringify(altered));
const forged = mutateProgramCertificate(proof, product, '.param 0)', '.param 1)', '["param",0]', '["param",1]');
const bytes = withoutSourceProofs(forged);
requireClosedCompletion(kernel('coherent', save(join(wrong, 'Coherent.lean'), bytes)),
  bytes, 'changed product', 22, 'callee-only');
for (const [label, text, claim] of [['Forged', forged, 'source_eq'+product], ['Stale', proof, 'json_matches']]) {
  const path = save(join(wrong, label + '.lean'), text);
  falseClaim(kernel(label, path), label + ' signed product', path, claim);
}

const selection = {roots, exports: names.map((name, i) => ({name, function: i})), boundary:'checked_rust_scalars'};
const manifest = save(file('selection.json'), selection);
const emit = join(bin, 'scalar-unit-emit'), js = file('aeneas.mjs');
for (const dest of [js, file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-' + dest.split('/').at(-1), emit, ['aeneas', doc, manifest, dest, ...mode]);
}
matchPair(js, file('repeat.mjs'));
const order = 'generic modules require ordered roots with a checked scalar boundary';
const bad = 'expected ordered closed scalar roots and isolated signed Copy operations';
for (const [label, edit, message = bad] of [
  ['mixed', d => { d.records[2].fields[0].ty = 'u32'; }],
  ['alias', d => { d.records[2].fields[1].name = 'left'; }],
  ['layout', d => { d.functions[product].result.record = 0; }],
  ['repeatOperand', d => { d.functions[product].body[1][2][0][1] = 1; }],
  ['swapArm', d => { d.functions[2].body[2][1][1] = 2; }],
  ['private', d => { d.functions.at(-1).parameters[0].record = 2; }],
  ['unused', d => { d.records.push({name:'Extra', fields:[{name:'x',ty:'bool'}]}); }],
  ['root', (_, m) => { m.roots.reverse(); }],
  ['target', d => { d.source_target = null; }],
  ['foreign', d => { d.hosts = [{name:'foreign'}]; }],
  ['order', (_, m) => { m.exports[0].function = 2; }, order],
]) {
  const u = load(doc), m = load(manifest), dest = file(label + '.mjs');
  edit(u, m);
  absent(pair(dest));
  const result = f.invoke(label, emit, ['aeneas', save(file(label + '.json'), u),
    save(file(label + '-spec.json'), m), dest, ...mode]);
  refusal(result, label, 'scalar unit refused: ' + message, pair(dest));
}
const bindings = save(file('bindings.json'), {owned_collections:false});
const legacy = file('legacy.mjs');
copyFileSync(runtime, file('scalar.mjs'));
f.run('legacy', legacyReference(bin), [file('Generics.llbc'), legacy, bindings]);
const native = file('native');
f.run('rustc', 'rustc', ['--edition=2024','-Dwarnings','-C','overflow-checks=on',
  join(root, 'tools/generics_native.rs'), '-o', native]);
const rows = f.run('rows', native, [], input);
f.receipt.result = check(await moduleAt(js), rows);
assert.deepEqual(check(await moduleAt(legacy), rows), f.receipt.result);
f.receipt.hashes = Object.fromEntries(['unit.json','unit.lean','Generics.llbc','Generics.lean',
  'aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts','bindings.json','scalar.mjs',
  'rows.stdout','selection.json'].map(name => [name, hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas whole generic module', f.receipt.result);
