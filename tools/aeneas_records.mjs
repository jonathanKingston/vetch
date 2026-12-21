import {requireClosedCompletion} from './aeneas_completion.mjs';
// Fresh Rust -> Aeneas -> certified functional records -> Core -> Oxc.
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,writeFileSync,readFileSync,copyFileSync,rmSync} from 'node:fs';
import {join} from 'node:path';
import {legacyReference} from './aeneas_legacy_reference.mjs';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {requireLeanRejection,requireKernelFalseClaim,requireAeneasExporterRejection} from './lean_rejection.mjs';
import {replaceUnique,writeChanged,requireAbsent} from './record_rejection_checks.mjs';
import {mutateCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {requests,outcome,checkRecords} from './aeneas_record_checks.mjs';
const [stage,root,bundle]=process.argv.slice(2);
const out=join(root,'target/browser-fixtures/aeneas-records');
rmSync(out,{recursive:true,force:true});
mkdirSync(out,{recursive:true});
const rustEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[key];
const leanEnv={...process.env,LEAN_PATH:out+':'+process.env.LEAN_PATH};
const run=(command,args,env=process.env)=>execFileSync(command,args,{cwd:root,env,stdio:'inherit'});
const llbc=join(out,'Records.llbc');
run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=record_value_fixture','--crate-type=lib','--edition=2024','-C','overflow-checks=on',join(root,'tools/record_value_fixture.rs')],rustEnv);
run(join(bundle,'aeneas'),['-backend','lean',llbc,'-dest',out,'-namespace','RecordSource'],rustEnv);
run('lean',['-DwarningAsError=true',`--root=${out}`,'-o',join(out,'Records.olean'),join(out,'Records.lean')],leanEnv);
const doc=join(out,'unit.json'),cert=join(out,'Artifact.lean');
const exporter=join(root,'proof/RunAeneasScalar.lean');
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
const exportArgs=['-DwarningAsError=true','--run',exporter,'Records','RecordSource.snapshot,RecordSource.rewrite',doc,cert,'unit.json','--closed-calls'];
run('lean',exportArgs,leanEnv);
{const checked=spawnSync('lean',[...proofArgs,cert],{cwd:root,env:leanEnv,encoding:'utf8'});requireClosedCompletion(checked,readFileSync(cert,'utf8'),'Whole record certificate',JSON.parse(readFileSync(doc,'utf8')).functions.length);process.stdout.write(checked.stdout);}
const originalJSON=readFileSync(doc,'utf8'),originalCert=readFileSync(cert,'utf8');
function rejectedLean(file){
 const result=spawnSync('lean',[...proofArgs,file],{cwd:root,env:leanEnv,encoding:'utf8'});
 requireKernelFalseClaim(result,'record source/byte forgery');
}
try{
 // Correct tree, changed layout labels: exact document bytes must still agree.
 const changedLabels=replaceUnique(originalJSON,'"name":"count"','"name":"changed"','record layout labels');
 writeChanged(doc,originalJSON,changedLabels,'record layout labels');
 rejectedLean(cert);
 writeFileSync(doc,originalJSON);
 // Select a unique complete projection, rather than the first of many field prefixes.
 const jsonFrom='["field",1,0,["local",0]]',jsonTo='["field",1,1,["local",0]]';
 const termFrom='(.field 1 0 (.local 0))',termTo='(.field 1 1 (.local 0))';
 const changedJSON=replaceUnique(originalJSON,jsonFrom,jsonTo,'record projection JSON');
 const programTargets=(originalCert.match(/^def program\d+ : Tree := .*$/gm)||[]).filter(line=>line.includes(termFrom));
 assert.equal(programTargets.length,1,'unique source program projection');
 replaceUnique(programTargets[0],termFrom,termTo,'record source-program projection');
 const changedCert=mutateCertificate(originalCert,termFrom,termTo,jsonFrom,jsonTo);
 const bytesOnly=withoutSourceProofs(changedCert);
 writeChanged(doc,originalJSON,changedJSON,'record projection JSON');
 writeChanged(cert,originalCert,bytesOnly,'record projection byte-only certificate');
 const byteControl=spawnSync('lean',[...proofArgs,cert],{cwd:root,env:leanEnv,encoding:'utf8'});
 requireClosedCompletion(byteControl,bytesOnly,'Record coherent byte-only control',JSON.parse(originalJSON).functions.length,'callee-only');
 process.stdout.write(byteControl.stdout);process.stderr.write(byteControl.stderr);
 writeChanged(cert,bytesOnly,changedCert,'record projection source certificate');
 rejectedLean(cert);
}finally{writeFileSync(doc,originalJSON);writeFileSync(cert,originalCert)}
const refused=join(out,'refused.json'),refusedCert=join(out,'Refused.lean');
function refusesExport(module,roots,reason){
 requireAbsent([refused,refusedCert],'record exporter before');
 const result=spawnSync('lean',['-DwarningAsError=true','--run',exporter,module,roots,refused,refusedCert,'refused.json','--closed-calls'],{cwd:root,env:leanEnv,encoding:'utf8'});
 requireAeneasExporterRejection(result,'record exporter '+roots,reason);
 requireAbsent([refused,refusedCert],'record exporter after');
}
// Charon erases this nominal empty record to a local Unit alias: do not emit void.
refusesExport('Records','RecordSource.empty',{kind:'erased-nominal',declaration:'RecordSource.Empty'});
writeFileSync(join(out,'ForeignRecords.lean'),'import Records\nopen Aeneas Aeneas.Std\ndef foreignRecord (n : U32) : Result RecordSource.Counter := .ok ⟨n,true⟩\n');
run('lean',['-DwarningAsError=true',`--root=${out}`,'-o',join(out,'ForeignRecords.olean'),join(out,'ForeignRecords.lean')],leanEnv);
refusesExport('ForeignRecords','foreignRecord',{kind:'foreign-record'});
const emitter=join(root,'target/emitter/debug/scalar-unit-emit');
const checker=join(root,'target/emitter/debug/scalar-unit-check');
const manifests={};
const modules={};
for(const frontend of ['aeneas','llbc']){
 const manifest={roots:frontend==='aeneas'?['RecordSource.snapshot','RecordSource.rewrite']:['snapshot','rewrite'],exports:[{name:'snapshot',function:0},{name:'rewrite',function:1}],boundary:'checked_rust_scalars'};
 const config=join(out,`${frontend}.json`);writeFileSync(config,JSON.stringify(manifest));manifests[frontend]=config;
 const module=join(out,`${frontend}.mjs`);run(emitter,[frontend,frontend==='aeneas'?doc:llbc,config,module]);
 modules[frontend]=await import(pathToFileURL(module));
}
for(const frontend of ['aeneas','llbc']){
 const config=join(out,`${frontend}-public-record.json`);
 writeFileSync(config,JSON.stringify({roots:[frontend==='aeneas'?'RecordSource.advance':'advance'],exports:[{name:'advance',function:0}],boundary:'checked_rust_scalars'}));
 const refused=join(out,`${frontend}-public-record.mjs`);
 const outputs=[refused,refused.replace(/\.mjs$/,'.d.mts')];
 requireAbsent(outputs,'public record parameter before');
 const result=spawnSync(emitter,[frontend,frontend==='aeneas'?doc:llbc,config,refused],{encoding:'utf8'});
 requireLeanRejection(result,frontend+' public record parameter','UnsupportedSignature');
 requireAbsent(outputs,'public record parameter after');
}
const legacy=join(out,'legacy.mjs'),legacyConfig=join(out,'legacy.json');
writeFileSync(legacyConfig,JSON.stringify({owned_collections:true,export_only:['snapshot','rewrite']}));
run(legacyReference(join(root,'target/emitter/debug')),[llbc,legacy,legacyConfig]);
copyFileSync(join(stage,'dist/scalar.mjs'),join(out,'scalar.mjs'));
const legacyModule=await import(pathToFileURL(legacy));
const native=join(out,'native');run('rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/record_frontend_native.rs'),'-o',native],rustEnv);
const input=requests.map(([name,args])=>name+' '+args.join(' ')).join('\n')+'\n';
const nativeRows=execFileSync(native,[],{input,encoding:'utf8'}).trim().split('\n');
assert.equal(nativeRows.length,48);
for(const frontend of ['aeneas','llbc']){
 const coreInput=requests.map(([name,args])=>(name==='snapshot'?0:1)+' '+args.join(' ')).join('\n')+'\n';
 const coreRows=execFileSync(checker,[frontend,frontend==='aeneas'?doc:llbc,manifests[frontend]],{input:coreInput,encoding:'utf8'}).trim().split('\n');
 assert.equal(coreRows.length,48);
 requests.forEach(([name,args],i)=>{
  const expected=nativeRows[i]==='panic'?'panic':JSON.parse(nativeRows[i]);
  assert.deepEqual(coreRows[i]==='panic'?'panic':JSON.parse(coreRows[i]),expected);
  assert.deepEqual(outcome(modules[frontend][name],args),expected);
  assert.deepEqual(outcome(legacyModule[name],args),expected);
 });
}
checkRecords(modules.aeneas,modules.llbc);
writeFileSync(join(out,'types.mts'),`import * as a from './aeneas.mjs'; import * as b from './llbc.mjs';
for(const m of [a,b]){const s=m.snapshot(7,true);const n:number=s.after.count;const flag:boolean=s.before.enabled;void n;void flag;
const r:typeof s=m.rewrite(7,true,false);void r;
// @ts-expect-error Nested field is a Boolean.
const bad:number=s.alias.enabled;void bad;
// @ts-expect-error Public input is a u32 Number.
m.snapshot(1n,true);
// @ts-expect-error Private helper is not exported.
m.advance(s.before);
}
`);
run('node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
console.log('48 fresh Aeneas record cases matched native Rust, both Core interpreters, both Oxc paths and the existing emitter; four source bodies/callee links and exact layout/body bytes kernel checked, with forgery and erased/foreign-record refusal checks.');
run('node',[join(root,'tools/aeneas_live_products.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'products')]);
run('node',[join(root,'tools/aeneas_record_updates.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'updates')]);
run('node',[join(root,'tools/aeneas_record_updates.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'signed-updates'),'--signed-stores']);
run('node',[join(root,'tools/aeneas_record_updates.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'text-updates'),'--text-stores']);
run('node',[join(root,'tools/aeneas_pair_updates.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'pairs'),join(out,'scalar.mjs')]);
run('node',[join(root,'tools/aeneas_option_values.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'choices')]);
run('node',[join(root,'tools/aeneas_text_presence.mjs'),stage,bundle,join(root,'target/emitter/debug'),
  join(root,'target/compact-scanner/debug/scalar-unit-emit'),join(out,'presence')]);
run('node',[join(root,'tools/aeneas_static_text.mjs'),stage,bundle,join(root,'target/emitter/debug'),
  join(root,'target/compact-scanner/debug/scalar-unit-emit'),join(out,'static-text')]);
run('node',[join(root,'tools/aeneas_fresh_records.mjs'),stage,bundle,join(root,'target/emitter/debug'),
  join(root,'target/compact-scanner/debug/scalar-unit-emit'),join(out,'fresh-records')]);
run('node',[join(root,'tools/aeneas_guarded_rem.mjs'),stage,bundle,join(root,'target/emitter/debug'),
  join(root,'target/compact-scanner/debug/scalar-unit-emit'),join(out,'guarded-rem')]);
run('node',[join(root,'tools/aeneas_guarded_rem.mjs'),stage,bundle,join(root,'target/emitter/debug'),
  join(root,'target/compact-scanner/debug/scalar-unit-emit'),join(out,'checked-rem'),'--checked-method']);
run('node',[join(root,'tools/aeneas_option_fields.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'fields')]);
run('node',[join(root,'tools/aeneas_option_results.mjs'),bundle,join(root,'target/emitter/debug'),join(out,'results')]);
for(const suite of ['result_inputs','returned_results','signed_results','result_records','text_result_flow','unit_results'])
  run('node',[join(root,'tools/aeneas_option_results.mjs'),bundle,join(root,'target/emitter/debug'),join(out,suite),suite]);
