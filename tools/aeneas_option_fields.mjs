// Same Rust source as the production CLI optional-field test.
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
import {falseClaim,mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {replaceUnique} from './record_rejection_checks.mjs';
import {absent,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success} from './cli_parity/checks.mjs';
import {checkOptionFields} from './aeneas_option_field_checks.mjs';

const [bundle,bin,out]=process.argv.slice(2).map(s=>resolve(s));
assert.equal(process.argv.length,5);
mkdirSync(out);
const file=n=>join(out,n);
const source='tools/cli_equivalence/option_fields.rs';
const rust={RUSTUP_TOOLCHAIN:read(join(root,'rust-toolchain.toml')).match(/channel = "([^"]+)"/)[1]};
const opts=['--edition=2024','-C','overflow-checks=on'];
const llbc=file('Fields.llbc'),src=file('Fields.lean');
const kernel=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true','--root='+out];
const env={LEAN_PATH:out+':'+process.env.LEAN_PATH};
success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
  '--dest-file='+llbc,'--','--crate-type=lib','--out-dir='+out,...opts,source],rust),'optional field Charon');
success(run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','SourceFields'],rust),'optional field Aeneas');
success(run('lean',[...kernel,'-o',file('Fields.olean'),src],env),'optional field source');
const names=['maybe','flag'],roots=names.map(n=>'SourceFields.'+n);
const request=(key,flags)=>['Fields',roots.join(','),file(key+'.json'),file(key+'.lean'),key+'.json','--closed-calls',...flags];
const requests=[request('Plain',[]),request('Artifact',['--option-values'])];
const outcomes=file('outcomes.json');
success(run('lean',['-j1','-DwarningAsError=true','--run','proof/RunAeneasScalar.lean','--batch','Fields',
  save(file('batch.json'),requests),outcomes],env),'optional field exports');
assert.deepEqual(load(outcomes),[{exit_code:1,error:'Aeneas option record fields are outside current admission'},{exit_code:0,error:''}]);
absent([file('Plain.json'),file('Plain.lean')]);
const cert=file('Artifact.lean'),doc=file('Artifact.json'),unit=load(doc);
assert.deepEqual(unit.functions.map(f=>f.name),roots);
const proof=p=>run('lean',[...kernel,p],env);
function checkProof(p,mode='whole'){
  const result=proof(p);
  if(result.status!==0)success(result,p);
  const log=requireClosedCompletion(result,read(p),p,2,mode);
  for(const [,axioms] of log.matchAll(/depends on axioms: \[([^\]]*)\]/g))
    assert(axioms.split(',').every(a=>['propext','Classical.choice','Quot.sound'].includes(a.trim())),p);
  save(p+'.log',log);
}
checkProof(cert);
// Both parameters are Boolean. A changed selector is still well typed.
// Check the forged document bytes alone before rejecting the source.
const changed=mutateProgramCertificate(read(cert),1,'.param 1','.param 0','["param",1]','["param",0]');
const body=JSON.stringify(unit.functions[1].body);
const altered=replaceUnique(body,'["param",1]','["param",0]','presence flag');
mkdirSync(file('changed'));
save(file('changed/Artifact.json'),replaceUnique(read(doc),body,altered,'flag body'));
checkProof(save(file('changed/Bytes.lean'),withoutSourceProofs(changed)),'callee-only');
for(const [tag,code,obligation] of [['Source',changed,'source_eq1'],['Stale',read(cert),'json_matches']]){
  const p=save(file('changed/'+tag+'.lean'),code),result=proof(p);
  save(p+'.log',(result.stdout??'')+(result.stderr??''));
  falseClaim(result,tag,p,obligation);
}
const native=file('native');
success(run('rustc',[...opts,'--cfg','native_oracle',source,'-o',native],rust),'native compile');
const rows=success(run(native,[]),'native').trim().split('\n').map(s=>JSON.parse(s));
assert.equal(rows.length,32);
save(file('native.json'),rows);
const cases=rows.flatMap(([n,b,x,row,flags])=>[[0,[n,b],row],[1,[x,b,n],flags]]);
const input=cases.map(([id,args])=>[id,...args].join(' ')).join('\n')+'\n';
const bindings=save(file('bindings.json'),{owned_collections:true,export_only:names});
const legacy=file('legacy.mjs');
success(run(legacyReference(bin),[llbc,legacy,bindings],{PATH:''}),'legacy optional fields');
const contracts=new Contracts(out),before=await contracts.surface(legacy,names);
const report={source:hash(source),revision:success(run('git',['rev-parse','HEAD']),'revision').trim(),
  inputs:{},native:cases.length,refused:['plain','Source','Stale'],checks:{}};
for(const frontend of ['aeneas','llbc']){
  const sourceFile=frontend==='aeneas'?doc:llbc;
  const spec=save(file(frontend+'.json'),{roots:frontend==='aeneas'?roots:names,
    exports:names.map((name,i)=>({name,function:i})),boundary:'checked_rust_scalars'});
  const args=[frontend,sourceFile,spec];
  const core=spawnSync(join(bin,'scalar-unit-check'),args,{input,encoding:'utf8',timeout:120000,env:{...process.env,PATH:''}});
  const result=success(core,frontend+' optional field Core');
  assert.deepEqual(result.trim().split('\n').map(s=>JSON.parse(s)),cases.map(c=>c[2]));
  save(file(frontend+'.jsonl'),result);
  const js=file(frontend+'.mjs'),again=file(frontend+'-repeat.mjs');
  for(const target of [js,again]){
    absent(pair(target));
    success(run(join(bin,'scalar-unit-emit'),[...args,target],{PATH:''}),frontend);
  }
  matchPair(js,again);
  contracts.compare(before,await contracts.surface(js,names),{maybe:'maybe',flag:'flag'});
}
contracts.check();
for(const key of ['legacy','llbc','aeneas']){
  const api=await moduleAt(file(key+'.mjs'));
  for(const [id,args,expected] of cases)assert.deepEqual(api[names[id]](...args),expected);
  report.checks[key]=checkOptionFields(api);
}
for(const [tag,reason,mutate] of [
  ['unknown-record','unknown functional record',u=>u.functions[0].body[2][1][1]=8],
  ['missing-field','functional record field count mismatch',u=>u.functions[1].body[2][1][2].pop()],
  ['duplicate','duplicate/empty functional record name',u=>u.records[1].name=u.records[0].name],
  ['unsafe-key','unsupported functional record field',u=>u.records[0].fields[0].name='__proto__'],
  ['unknown-payload','unsupported option payload',u=>u.functions[0].body[3][1][2][0][1]='str'],
]){
  const copy=structuredClone(unit);
  mutate(copy);assert.notDeepEqual(unit,copy);
  const js=file(tag+'.mjs');
  absent(pair(js));
  const proc=run(join(bin,'scalar-unit-emit'),['aeneas',save(file(tag+'.json'),copy),file('aeneas.json'),js],{PATH:''});
  refusal(proc,tag,'scalar unit refused: '+reason,pair(js));
  report.refused.push(tag);
}
for(const key of ['Fields.llbc','Fields.lean','bindings.json','Artifact.lean','Artifact.json','native.json',
  'legacy.mjs','legacy.d.mts','aeneas.mjs','aeneas.d.mts','llbc.mjs','llbc.d.mts'])report.inputs[key]=hash(file(key));
report.complete=true;
save(file('report.json'),report);
console.log('Optional fields in fresh records across native Rust, both Core interpreters and both Oxc routes',report.native,report.checks,report.refused.length);
