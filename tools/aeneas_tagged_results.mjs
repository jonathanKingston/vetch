// Two independently checked Result documents share an extraction and
// a public module. Each selected tagged root gets a separate certificate.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {functionalFixture} from './aeneas_functional_fixture.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {target64} from './aeneas_target64_fixture.mjs';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {absent,hash,load,matchPair,moduleAt,pair,read,refusal,root,save} from './cli_parity/checks.mjs';
import {allNames,check,checkAll,checkOne,commands,expected,individual,names} from './aeneas_tagged_results_cases.mjs';

assert.equal(process.argv.length,7);
const [stage,bundle,bin,out,runtime]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(out,name);
mkdirSync(out);
const f=functionalFixture({root,stage,bundle,out,lean:'lean',integrated:true});
f.receipt.extraction=f.extract('Probe','AuditSource',join(root,'tools/result_try.rs'),false,'result_try');
const {artifacts,flags,llbc,header}=target64(f,file,'Probe');
const roots=selected=>selected.map(name=>'AuditSource.'+name);
const manifest=selected=>({roots:roots(selected),exports:selected.map((name,i)=>({name,function:i})),
  boundary:'checked_rust_scalars',source_artifacts:artifacts});
const scalar=allNames.filter(n=>!names.includes(n));
const selections=[...names.map(name=>[name]),names,scalar];
const counts=[2,4,3,5,6];
const ordinary=f.invoke('ordinary','lean',f.exportArgs('Probe',roots(names),'ordinary',[]));
f.refused(ordinary,'functional enum requires a closed U32 discriminant observer','uncaught exception: ','ordinary',['.json','.lean']);
const mode='--tagged-results';
const requests=selections.map((selected,i)=>f.exportArgs('Probe',roots(selected),'unit'+i,
  [...flags,i===4?'--bound-scalar-results':mode]).slice(3));
const ledger=file('outcomes.json');
absent([ledger]);
f.run('export','lean',['-DwarningAsError=true','--run',join(root,'proof/RunAeneasScalar.lean'),
  '--batch','Probe',save(file('requests.json'),requests),ledger]);
assert.deepEqual(load(ledger),requests.map(()=>({error:'',exit_code:0})));
const kernel=(label,path)=>f.invoke(label,'lean',[...f.kernel,path]);
const complete=(label,path,count,kind='whole')=>requireClosedCompletion(kernel(label,path),read(path),label,count,kind);
const files=['Probe.llbc','Probe.lean','header.json','requests.json','outcomes.json'];
for (const [i,selected] of selections.entries()){
  const stem='unit'+i,doc=file(stem+'.json'),proof=file(stem+'.lean');
  const tag=i===4?'aeneas_bound_scalar_results':'aeneas_tagged_results';
  const entry=load(doc)[tag];
  assert.deepEqual(entry.source_target,header);
  assert.deepEqual(entry.functions.slice(0,selected.length).map(x=>x.name),roots(selected));
  assert.equal(entry.functions.length,counts[i]);
  complete('kernel-'+i,proof,counts[i]);
  files.push(stem+'.json',stem+'.lean');
}
const input=read(file('unit3.json')),wide=read(file('unit4.json'));
const combined={tagged_indices:names.map(n=>allNames.indexOf(n)),tagged:input,scalar:wide};
const spec=manifest(allNames);
const combinedDoc=save(file('module.json'),combined),combinedSpec=save(file('selection.json'),spec);
const emit=join(bin,'scalar-unit-emit');
function produce(stem,doc,selection,flag) {
  const js=file(stem+'.mjs');
  absent(pair(js));
  f.run(stem,emit,['aeneas',doc,selection,js,flag]);
  files.push(stem+'.mjs',stem+'.d.mts');
  return js;
}
const js=produce('aeneas',combinedDoc,combinedSpec,'--result-module');
matchPair(js,produce('repeat',combinedDoc,combinedSpec,'--result-module'));
files.push('module.json','selection.json');
copyFileSync(runtime,file('scalar.mjs'));
assert.equal(hash(runtime),hash(file('scalar.mjs')));
const native=file('native');
f.run('rustc','rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/result_try_native.rs'),'-o',native]);
const rows=f.run('rows',native,[],commands);
function legacy(stem,bindings) {
  const dest=file(stem+'.mjs');
  absent(pair(dest));
  f.run(stem,legacyReference(bin),[llbc,dest,bindings]);
  files.push(stem+'.mjs',stem+'.d.mts');
  return dest;
}
const original=legacy('legacy',save(file('bindings.json'),{}));
for(const path of [js,original])assert.deepEqual(checkAll(await moduleAt(path),rows),expected);
for(const [i,selected] of selections.slice(0,4).entries()) {
  const stem=i===3?'tagged':selected[0];
  const chosen=save(file(stem+'-selection.json'),manifest(selected));
  const path=produce(stem+'-aeneas',file('unit'+i+'.json'),chosen,mode);
  const old=legacy(stem+'-legacy',save(file(stem+'-bindings.json'),{export_only:selected}));
  files.push(stem+'-selection.json',stem+'-bindings.json');
  for(const target of [old,path]) {
    const api=await moduleAt(target);
    const result=i===3?check(api,rows):checkOne(api,rows,stem);
    assert.deepEqual(result,individual[stem]);
  }
}
files.push('rows.stdout','bindings.json','scalar.mjs');
// A coherent mutation still has to prove its own bytes and all resolver
// claims. It must then fail on the original source, at the intended role.
for (const [stem,index,before,after] of [['changed-limit',1,100,101],['changed-error',2,2,7]]) {
  const folder=file(stem);
  mkdirSync(folder);
  const from='["literal",'+before+']',to='["literal",'+after+']';
  assert.equal(input.split(from).length,2);
  save(join(folder,'unit3.json'),input.replace(from,to));
  const proof=read(file('unit3.lean'));
  const forged=mutateProgramCertificate(proof,index,'.literal ⟨'+before+', by decide⟩',
    '.literal ⟨'+after+', by decide⟩',from,to);
  complete(stem+'-coherent',save(join(folder,'Coherent.lean'),withoutSourceProofs(forged)),5,'callee-only');
  const wrong=save(join(folder,'Forged.lean'),forged);
  f.checkFalseClaim(stem+'-forged', stem, wrong, 'source_eq'+index);
  if(index===1) {
    const path=save(join(folder,'Stale.lean'),proof);
    f.checkFalseClaim(stem+'-stale', 'stale tagged Result bytes', path, 'json_matches');
  }
}
const stale=file('scalar-binding');
mkdirSync(stale);
const digest=header.llbc_sha256;
assert.equal(wide.split(digest).length,2);
save(join(stale,'unit4.json'),wide.replace(digest,'0'.repeat(64)));
const path=save(join(stale,'Stale.lean'),read(file('unit4.lean')));
f.checkFalseClaim('stale-binding', 'stale scalar Result header', path, 'json_matches');
const last=xs=>xs.at(-1);
const controls=[
  ['group-empty',g=>g.tagged_indices=[]],
  ['group-order',g=>g.tagged_indices.reverse()],
  ['group-repeat',g=>g.tagged_indices[2]=1],
  ['group-extra',g=>g.tagged_indices.push(8)],
  ['group-cross',g=>g.tagged_indices=[0,3,5]],
  ['group-role',g=>g.tagged=g.scalar],
  ['group-hidden',g=>g.fallback='other'],
  ['entry-order',(_,s)=>s.exports[0].function=1],
  ['entry-alias',(_,s)=>s.exports[0].name='different'],
  ['source-absent',(_,s)=>delete s.source_artifacts],
  ['source-lean',(_,s)=>s.source_artifacts.lean_module+=' '],
  ['source-llbc',(_,s)=>s.source_artifacts.llbc+=' '],
  ['root-private',(_,s)=>{s.roots[1]='AuditSource.limit';s.exports[1].name='limit';}],
  ['scalar-cross',g=>{const d=JSON.parse(g.scalar);d.aeneas_bound_scalar_results.source_target.llbc_sha256='0'.repeat(64);g.scalar=JSON.stringify(d);}],
  ['scalar-field',g=>{const d=JSON.parse(g.scalar);d.aeneas_bound_scalar_results.records[0].fields[0].name='foreign';g.scalar=JSON.stringify(d);}],
  ['scalar-root',g=>{const d=JSON.parse(g.scalar);d.aeneas_bound_scalar_results.functions[0].name='AuditSource.foreign';g.scalar=JSON.stringify(d);}],
  ['scalar-plain',g=>g.scalar=g.scalar.replace('aeneas_bound_scalar_results','aeneas_scalar_results')],
];
const tags=[
  ['source-tagged',d=>d.source_target.lean_sha256='0'.repeat(64)],
  ['disguised-role',d=>d.functions[0].body[2][1]=d.functions[4].name],
  ['unused-callee',d=>d.functions.push({...last(d.functions),name:'AuditSource.extra'})],
  ['spliced-order',d=>d.functions.splice(3,2,d.functions[4],d.functions[3])],
  ['wrong-helper',d=>{d.functions[3].name='AuditSource.other';d.functions[0].body[2][1]='AuditSource.other';d.functions[0].body[3][2][3][2][1]='AuditSource.other';}],
  ['foreign-pair',d=>last(d.records).name='AuditSource.Foreign'],
  ['pair-field',d=>last(d.records).fields[0].name='renamed'],
  ['payload-label',d=>d.records[2].fields[0].name='limit'],
  ['foreign-error',d=>{for(const row of d.records)row.name=row.name.replace('Fault','Foreign');}],
  ['foreign-variant',d=>{d.records[0].fields[1].name='Changed';d.records[2].name='AuditSource.Fault.Changed';}],
  ['wrong-slot',d=>d.records[0].fields[1].ty.option.record=1],
  ['missing-tag',d=>d.functions[3].body[2][1][2][2][0]=['none',{record:1}]],
  ['two-tags',d=>d.functions[3].body[2][1][2][2][1]=['some',['record',2,[['param',0],['param',1]]]]],
  ['moved-error',d=>d.functions[0].body[3][3][1][2][1]=0],
  ['stale-local',d=>d.functions[0].body[3][2][3][3][1][1]=0],
  ['flipped-arms',d=>d.functions[1].body[3].splice(2,2,d.functions[1].body[3][3],d.functions[1].body[3][2])],
  ['payload-index',d=>d.functions[2].body[3][3][2][1][2]=0],
  ['payload-default',d=>d.functions[2].body[3][3][2][2][2]=['ret',['literal',0]]],
  ['bad-success',d=>d.functions[0].result.result[0].record=3],
  ['unit-panic',d=>d.functions[4].body[3]=['panic']],
  ['missing-call',d=>d.functions.pop()],
  ['wrong-boundary',d=>d.functions[1].parameters[0]='u32'],
  ['excess',d=>d.unchecked=true],
];
for(const [id,alter] of tags)controls.push([id,g=>{
  const d=JSON.parse(g.tagged);
  alter(d.aeneas_tagged_results);
  g.tagged=JSON.stringify(d);
}]);
const refusals=new Map();
for(const [reason,ids] of [
  ["expected ordered Result groups from one public source",["group-empty","group-order","group-repeat","group-extra","group-hidden","entry-order","entry-alias","source-absent","scalar-field"]],
  ["missing functional root/callee",["group-cross","missing-call"]],
  ["Aeneas tagged Results: unknown field `aeneas_bound_scalar_results`, expected `aeneas_tagged_results` at line 1 column 30",["group-role"]],
  ["Aeneas source artifact byte binding mismatch",["source-lean","source-llbc","scalar-cross","source-tagged"]],
  ["unexpected or unreachable tagged Result helper",["root-private","disguised-role","unused-callee","spliced-order"]],
  ["expected a direct or arithmetic scalar Rust Result",["scalar-root","scalar-plain"]],
  ["tagged Result disagrees with its original declaration or layout",["wrong-helper","foreign-pair","pair-field","wrong-boundary"]],
  ["expected positional payload field",["payload-label"]],
  ["Aeneas payload output disagrees with Rust signature or nominal layout",["foreign-error","foreign-variant"]],
  ["invalid functional payload layout",["wrong-slot"]],
  ["expected a closed scalar payload constructor",["missing-tag","two-tags"]],
  ["expected a closed tagged Result traversal",["moved-error","stale-local","flipped-arms","payload-index","payload-default","bad-success","unit-panic"]],
]) for(const id of ids)refusals.set(id,reason);
assert.equal(controls.length,40);
for(const [id,alter] of controls) {
  const group=structuredClone(combined),selection=structuredClone(spec);
  alter(group,selection);
  assert.notDeepEqual([group,selection],[combined,spec]);
  let reason=refusals.get(id);
  if(id==='excess') {
    const key='"unchecked"';
    const column=Buffer.byteLength(group.tagged.slice(0,group.tagged.indexOf(key)+key.length));
    reason="Aeneas tagged Results: unknown field `unchecked`, expected one of `version`, `functions`, `records`, `enums`, `hosts`, `source_target` at line 1 column "+column;
  }
  assert(reason,id);
  refusals.delete(id);
  const bad=file(id+'.mjs');
  absent(pair(bad));
  const changed=JSON.stringify(selection)===JSON.stringify(spec)?combinedSpec:save(file(id+'-spec.json'),selection);
  const args=['aeneas',save(file(id+'.json'),group),changed,bad,'--result-module'];
  refusal(f.invoke(id,emit,args),id,'scalar unit refused: '+reason,pair(bad));
}
assert.equal(refusals.size,0);
f.receipt.hashes=Object.fromEntries(files.map(n=>[n,hash(file(n))]));
f.receipt.result=expected;
f.receipt.refusals={reader:controls.length,ordinary:1,source:2,bytes:2};
f.receipt.complete=true;
f.save();
console.log('Aeneas tagged and scalar Result module',expected,f.receipt.refusals);
