// One extraction, eight independently checked documents, one Oxc module.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {checkParts} from './aeneas_payload_module_controls.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, root, save} from './cli_parity/checks.mjs';
import {check, commands, expected, lateInvalid, names} from './aeneas_payload_module_cases.mjs';

assert.equal(process.argv.length, 7);
const [stage, bundle, bin, out, runtime] = process.argv.slice(2).map(v => resolve(v));
const file = name => join(out, name);
mkdirSync(out);
const f = functionalFixture({root, stage, bundle, out, lean:'lean', integrated:true});
const rust = join(root, 'tools/payload_enum.rs');
f.receipt.extraction = f.extract('Payload', 'AuditSource', rust, false, 'payload_enum');
const {artifacts, header, flags, llbc} = target64(f, file, 'Payload');
const roots = names.map(name => 'AuditSource.' + name);
const descriptors = [
  ['shape', 'payload_outputs', 1],
  ['event', 'nested_payloads', 3, 'nested-outputs'],
  ['perimeter', 'payload_reads', 2],
  ['pair', 'payload_pairs', 1],
  ['score', 'nested_reads', 2, 'nested-reads'],
  ['tag', 'payload_records', 2, 'payload-records'],
  ['tagged_size', 'payload_records', 4, 'payload-observers'],
  ['reshape', 'payload_maps', 1],
];
assert.deepEqual(descriptors.map(([name]) => name),names);

// Four previous jobs in this build consume exactly this source pair.
// Check the completed command, its kernel output and each input hash
// before using a byte of their reports. The remaining single-root jobs
// use a different extraction namespace, so build fresh witnesses here.
function prior(name, directory, count) {
  const dir = join(dirname(out),'aeneas-' + directory);
  const at = key => join(dir,key);
  const report = load(at('report.json'));
  assert.equal(report.complete,true);
  assert.equal(report.extraction.rust,hash(rust));
  for (const part of ['Payload.llbc','Payload.lean']) {
    assert.equal(hash(at(part)),hash(file(part)));
    assert.equal(hash(at(part)),report.hashes[part]);
  }
  const positive = report.commands.filter(c => c.label === 'positive');
  assert.equal(positive.length,1);
  const [cmd] = positive;
  assert.equal(cmd.command,'lean');
  assert.deepEqual(cmd.argv,[...f.kernel.slice(0,-1),'--root='+dir,at('unit.lean')]);
  const stdout = read(at('positive.stdout')), stderr = read(at('positive.stderr'));
  requireClosedCompletion({...cmd,stdout,stderr},read(at('unit.lean')),name,count);
  for (const suffix of ['json','lean']) {
    const path = at('unit.'+suffix);
    assert.equal(hash(path),report.hashes['unit.'+suffix]);
    copyFileSync(path,file(name+'.'+suffix));
  }
  return hash(at('report.json'));
}
const parts = [];
f.receipt.proofs = {};
for (const [i,[name, role, count, previous]] of descriptors.entries()) {
  const path = file(name+'.lean');
  if (previous) {
    f.receipt.proofs[name] = {prior:prior(name,previous,count)};
  } else {
    const mode = '--'+role.replaceAll('_','-');
    f.run(name+'-export','lean',f.exportArgs('Payload',[roots[i]],name,[...flags,mode]));
    const result = f.invoke(name+'-kernel','lean',[...f.kernel,path]);
    requireClosedCompletion(result,read(path),name,count);
    f.receipt.proofs[name] = {kernel:hash(file(name+'-kernel.stdout'))};
  }
  const document = read(file(name+'.json')), envelope = JSON.parse(document);
  const key = 'aeneas_'+role;
  assert.deepEqual(Object.keys(envelope),[key]);
  assert.deepEqual(envelope[key].source_target,header);
  assert.equal(envelope[key].functions.length,count);
  assert.equal(envelope[key].functions[0].name,roots[i]);
  parts.push(document);
}
const target = {roots,exports:names.map((name,functionIndex)=>({name,function:functionIndex})),
  boundary:'checked_rust_scalars',source_artifacts:artifacts};
const input = save(file('parts.json'),parts);
const spec = save(file('selection.json'),target);
const emit = join(bin,'scalar-unit-emit'), mode = '--payload-module', js = file('aeneas.mjs');
for (const dest of [js,file('repeat.mjs')]) {
  absent(pair(dest));
  f.run('emit-'+dest.split('/').at(-1),emit,['aeneas',input,spec,dest,mode]);
}
matchPair(js,file('repeat.mjs'));
assert.doesNotMatch(read(js),/\bimport\b/);
const controls = checkParts(f, file, emit, mode, parts, target);
const bindings = save(file('bindings.json'),{owned_collections:false});
copyFileSync(runtime,file('scalar.mjs'));
assert.equal(hash(runtime),hash(file('scalar.mjs')));
const legacy = file('legacy.mjs');
f.run('legacy',legacyReference(bin),[llbc,legacy,bindings]);
const native = file('native');
f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',
  join(root,'tools/payload_enum_native.rs'),'-o',native]);
const rows = f.run('rows',native,[],commands.join('\n')+'\n');
for (const path of [legacy,js]) {
  const api = await moduleAt(path);
  assert.deepEqual(check(api,rows),expected);
  lateInvalid(api,path===legacy);
}
f.receipt.result = expected;
f.receipt.stricterLateRefusals = 12;
f.receipt.refusals = controls.length;
f.receipt.hashes = Object.fromEntries(['Payload.llbc','Payload.lean','parts.json','selection.json',
  ...names.flatMap(n=>[n+'.json',n+'.lean']),'aeneas.mjs','aeneas.d.mts','legacy.mjs','legacy.d.mts',
  'bindings.json','scalar.mjs','rows.stdout'].map(name=>[name,hash(file(name))]));
f.receipt.complete = true;
f.save();
console.log('Aeneas payload module',names.length,'exports',expected,controls.length,'refusals');
