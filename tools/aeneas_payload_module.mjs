// One extraction, eight independently checked documents, one Oxc module.
import assert from 'node:assert/strict';
import {copyFileSync, mkdirSync} from 'node:fs';
import {dirname, join, resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {absent, hash, load, matchPair, moduleAt, pair, read, refusal, root, save} from './cli_parity/checks.mjs';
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
const invalid = 'expected one payload document per public root from the same extraction';
const stale = 'Aeneas source artifact byte binding mismatch';
const mismatch = 'functional read disagrees with original payload observations';
const change = (index,edit) => docs => {
  const object=JSON.parse(docs[index]);
  edit(Object.values(object)[0]);
  docs[index]=JSON.stringify(object);
};
const controls = [
  ['missing', docs=>docs.pop(), invalid],
  ['extra', docs=>docs.push(docs[0]), invalid],
  ['single', (docs,m)=>{docs.length=m.roots.length=m.exports.length=1;},invalid],
  ['non-document', docs=>{docs[7]='{}';}, invalid],
  ['last-malformed', docs=>{docs[7]=docs[7].slice(0,30);}, 'Aeneas payload maps: EOF while parsing a string at line 1 column 30'],
  ['other-target', change(7,d=>{d.source_target.llbc_sha256='0'.repeat(64);}),stale],
  ['stale-lean',(_,m)=>{m.source_artifacts.lean_module+=' ';}, stale],
  ['stale-rust',(_,m)=>{m.source_artifacts.llbc+=' ';},stale],
  ['missing-source',(_,m)=>{delete m.source_artifacts;},invalid],
  ['bad-boundary',(_,m)=>{m.boundary='checked_rust_text';},invalid],
  ['rename',(_,m)=>{m.exports[0].name='other';},invalid],
  ['duplicate',(_,m)=>{m.roots[5]=m.roots[0];},'duplicate/empty selected root'],
  ['wrong-function',(_,m)=>{m.exports[2].function=4;},invalid],
  ['drop-export',(_,m)=>m.exports.pop(),invalid],
  ['wrong-namespace',(_,m)=>{m.roots[1]='Foreign.event';},'expected a single top-level extraction namespace'],
  ['swap-documents', docs=>{[docs[0],docs[1]]=[docs[1],docs[0]];},'expected a closed nested payload constructor'],
  ['same-document', docs=>{docs[1]=docs[0];},'expected a closed scalar payload constructor'],
  ['renamed-child',change(1,d=>{for(const r of d.records.slice(8)) r.name=r.name.replace('Light','Forged');}),
    'nested payload disagrees with Rust signature or nominal layout'],
  ['earlier-flag',change(4,d=>{const b=d.functions[0].body[3][3];b[3]=b[3][3];}),mismatch],
  ['helper-read-order',change(4,d=>{
    const sum=d.functions[1].body[2][3];
    [sum[1],sum[2]]=[sum[2],sum[1]];
  }),mismatch],
];
for (const [id,edit,error] of controls) {
  const docs = [...parts], selection = structuredClone(target);
  edit(docs,selection);
  const bad = file(id+'.mjs');
  absent(pair(bad));
  const args = ['aeneas',save(file(id+'.json'),docs),save(file(id+'-spec.json'),selection),bad,mode];
  refusal(f.invoke(id,emit,args),id,'scalar unit refused: '+error,pair(bad));
}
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
