import { llbcDecls } from './llbc.mjs';
import {requireClosedCompletion} from './aeneas_completion.mjs';
// Executable metadata admission plus independently checked functional source.
import {execFileSync,spawnSync} from 'node:child_process';
import {mkdirSync,rmSync,writeFileSync,readFileSync,copyFileSync} from 'node:fs';
import {join,basename} from 'node:path';
import {pathToFileURL} from 'node:url';
import assert from 'node:assert/strict';
import {requireKernelFalseClaim,requireAeneasExporterRejection} from './lean_rejection.mjs';
import {replaceUnique,writeChanged,requireAbsent} from './record_rejection_checks.mjs';
import {mutateProgramCertificate,withoutSourceProofs} from './aeneas_certificate.mjs';
import {checkNominalTraits} from './nominal_trait_checks.mjs';
import {roots,requests,outcome,checkEmpty} from './empty_record_checks.mjs';
const [stage,root,bundle]=process.argv.slice(2),out=join(root,'target/browser-fixtures/empty-records');
rmSync(out,{recursive:true,force:true});mkdirSync(out,{recursive:true});
const rustEnv={...process.env,RUSTUP_TOOLCHAIN:readFileSync(join(root,'rust-toolchain.toml'),'utf8').match(/channel = "([^"]+)"/)[1]};
for(const key of ['DYLD_LIBRARY_PATH','DYLD_FALLBACK_LIBRARY_PATH','LD_LIBRARY_PATH'])delete rustEnv[key];
const env={...process.env,LEAN_PATH:out+':'+process.env.LEAN_PATH};
const run=(cmd,args,e=env)=>execFileSync(cmd,args,{env:e,cwd:root,stdio:'inherit'});
const llbc=join(out,'EmptySource.llbc'),meta=join(out,'translation.json'),doc=join(out,'unit.json'),cert=join(out,'Artifact.lean');
const exporter=join(root,'proof/RunAeneasScalar.lean');
const proofArgs=['-j1','-M4096','-DElab.async=false','-DwarningAsError=true'];
run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=empty_source','--crate-type=lib','--edition=2024','-C','overflow-checks=on',join(root,'tools/empty_record_fixture.rs')],rustEnv);
run(join(bundle,'aeneas'),['-backend','lean','-emit-json',llbc,'-dest',out,'-namespace','EmptySource'],rustEnv);
run('lean',['-DwarningAsError=true',`--root=${out}`,'-o',join(out,'EmptySource.olean'),join(out,'EmptySource.lean')]);
const args=(selected,output,proof,metadata=meta,source=llbc)=>['-DwarningAsError=true','--run',exporter,'EmptySource',selected,output,proof,basename(output),'--closed-calls','--nominal-types',metadata,source];
run('lean',args(roots.map(n=>'EmptySource.'+n).join(','),doc,cert));{const checked=spawnSync('lean',[...proofArgs,cert],{cwd:root,env,encoding:'utf8'});requireClosedCompletion(checked,readFileSync(cert,'utf8'),'Whole empty-record certificate',JSON.parse(readFileSync(doc,'utf8')).functions.length);process.stdout.write(checked.stdout);}
const originalDoc=readFileSync(doc,'utf8'),originalCert=readFileSync(cert,'utf8'),data=JSON.parse(originalDoc);
const declarations=new Map(data.functions.map(f=>[f.name,f]));
assert.equal(declarations.get('EmptySource.unit').result,'unit');assert.equal(declarations.get('EmptySource.unit_alias').result,'unit');
const empty=declarations.get('EmptySource.empty').result.record,other=declarations.get('EmptySource.other').result.record;
assert.notEqual(empty,other);assert.equal(declarations.get('EmptySource.empty_alias').result.record,empty);
assert.equal(data.records[empty].fields.length,0);assert.equal(data.records[other].fields.length,0);
// Matching JSON and tree edits must not bless a different nominal empty tag.
try{
 const entry=data.functions.find(f=>f.name==='EmptySource.empty');
 assert.equal(data.functions.filter(f=>f.name==='EmptySource.empty').length,1,'unique empty source function');
 assert.deepEqual(entry.body,['ret',['record',empty,[]]]);
 const jsonFrom=JSON.stringify(entry),jsonTo=JSON.stringify({...entry,body:['ret',['record',other,[]]]});
 const program=data.functions.indexOf(entry);
 const termFrom=`def program${program} : Tree := (.ret (.record ${empty} []))`;
 const termTo=`def program${program} : Tree := (.ret (.record ${other} []))`;
 const changedDoc=replaceUnique(originalDoc,jsonFrom,jsonTo,'empty-tag JSON');
 replaceUnique(originalCert,termFrom,termTo,'empty-tag source-program certificate');
 const changedCert=mutateProgramCertificate(originalCert,program,`(.record ${empty} [])`,`(.record ${other} [])`,`["record",${empty},[]]`,`["record",${other},[]]`);
 const bytesOnly=withoutSourceProofs(changedCert);
 writeChanged(doc,originalDoc,changedDoc,'empty-tag JSON');
 writeChanged(cert,originalCert,bytesOnly,'empty-tag byte-only certificate');
 const byteControl=spawnSync('lean',[...proofArgs,cert],{cwd:root,env,encoding:'utf8'});
 requireClosedCompletion(byteControl,bytesOnly,'Empty-record coherent byte-only control',JSON.parse(originalDoc).functions.length,'callee-only');
 process.stdout.write(byteControl.stdout);process.stderr.write(byteControl.stderr);
 writeChanged(cert,bytesOnly,changedCert,'empty-tag source certificate');
 const r=spawnSync('lean',[...proofArgs,cert],{env,cwd:root,encoding:'utf8'});
 requireKernelFalseClaim(r,'coherent empty-tag forgery');
}finally{writeFileSync(doc,originalDoc);writeFileSync(cert,originalCert)}
const originalMeta=JSON.parse(readFileSync(meta,'utf8')),originalSource=JSON.parse(readFileSync(llbc,'utf8'));
const emptyEntry=originalMeta.types.find(t=>t.lean_name==='EmptySource.Empty');assert(emptyEntry);
// Synthetic mutations of the actual emitted metadata/LLBC pair; no fake source outputs.
const mutations=[
 m=>{m.aeneas_version='wrong'},
 (m,s)=>{s.charon_version='wrong'},
 m=>{m.crate='wrong'},
 m=>{m.types.push({...m.types[0]})},
 (m,s)=>{llbcDecls(s.translated.type_decls).find(t=>t?.def_id===emptyEntry.def_id).generics.types=['T']},
 (m,s)=>{llbcDecls(s.translated.type_decls).find(t=>t?.def_id===emptyEntry.def_id).item_meta.is_extern=true},
 (m,s)=>{llbcDecls(s.translated.type_decls).find(t=>t?.def_id===emptyEntry.def_id).kind={Struct:[{}]}},
 m=>{m.types.find(t=>t.def_id===emptyEntry.def_id).def_id=999999},
 m=>{m.types.find(t=>t.def_id===emptyEntry.def_id).rust_name='wrong'},
 m=>{m.types.find(t=>t.def_id===emptyEntry.def_id).lean_file='Other.lean'},
 m=>{m.types.find(t=>t.def_id===emptyEntry.def_id).lean_name='Unit'},
 (m,s)=>{const f=structuredClone(llbcDecls(s.translated.fun_decls).find(f=>f?.item_meta.is_local&&f.src==='Normal'));f.src={TraitImpl:{trait_ref:{generics:{types:[{Untagged:{Adt:{id:emptyEntry.def_id}}}]}}}};s.translated.fun_decls.push({Ok: f})},
];
// Exact historical850 diagnostics, bound to identical AeneasNominal source bytes.
const metadataReasons=[
 {kind:'nominal-metadata',reason:'version'}, {kind:'nominal-metadata',reason:'version'},
 {kind:'nominal-metadata',reason:'crate'}, {kind:'nominal-metadata',reason:'duplicate'},
 ...Array.from({length:3},()=>({kind:'erased-nominal',declaration:'EmptySource.Empty'})),
 {kind:'nominal-metadata',reason:'unknown-id'}, {kind:'nominal-metadata',reason:'rust-path'},
 {kind:'nominal-metadata',reason:'module-name'},
 {kind:'erased-nominal',declaration:'EmptySource.Empty'}, {kind:'erased-nominal',declaration:'EmptySource.Empty'},
];
assert.equal(metadataReasons.length,mutations.length);
for(let i=0;i<mutations.length;i++){
 const m=structuredClone(originalMeta),s=structuredClone(originalSource);mutations[i](m,s);
 const mp=join(out,`bad-meta-${i}.json`),sp=join(out,`bad-source-${i}.llbc`),op=join(out,`refused-${i}.json`),cp=join(out,`Refused${i}.lean`);
 writeFileSync(mp,JSON.stringify(m));writeFileSync(sp,JSON.stringify(s));
 requireAbsent([op,cp],`metadata mutation ${i} before`);
 const r=spawnSync('lean',args('EmptySource.empty',op,cp,mp,sp),{env,cwd:root,encoding:'utf8'});
 requireAeneasExporterRejection(r,`metadata mutation ${i}`,metadataReasons[i]);
 requireAbsent([op,cp],`metadata mutation ${i} after`);
}
// No nominal hints are needed to compile a true Unit root, even in this crate.
checkNominalTraits({out,meta:originalMeta,source:originalSource,args,env,root});
const noHints=join(out,'no-hints.json');writeFileSync(noHints,JSON.stringify({...originalMeta,types:[]}));
const primitiveDoc=join(out,'primitive.json'),primitiveCert=join(out,'Primitive.lean');
run('lean',args('EmptySource.unit',primitiveDoc,primitiveCert,noHints));
assert.equal(JSON.parse(readFileSync(primitiveDoc,'utf8')).functions[0].result,'unit');
{const checked=spawnSync('lean',[...proofArgs,primitiveCert],{cwd:root,env,encoding:'utf8'});requireClosedCompletion(checked,readFileSync(primitiveCert,'utf8'),'Whole primitive Unit certificate',JSON.parse(readFileSync(primitiveDoc,'utf8')).functions.length);process.stdout.write(checked.stdout);}
const emitter=join(root,'target/emitter/debug/scalar-unit-emit'),checker=join(root,'target/emitter/debug/scalar-unit-check'),modules={};
for(const frontend of ['llbc','aeneas']){
 const config=join(out,`${frontend}.json`);writeFileSync(config,JSON.stringify({roots:roots.map(n=>frontend==='aeneas'?'EmptySource.'+n:n),exports:roots.map((name,functionIndex)=>({name,function:functionIndex})),boundary:'checked_rust_scalars'}));
 run(emitter,[frontend,frontend==='aeneas'?doc:llbc,config,join(out,`${frontend}.mjs`)]);modules[frontend]=await import(pathToFileURL(join(out,`${frontend}.mjs`)));
}
const legacyConfig=join(out,'legacy.json');writeFileSync(legacyConfig,JSON.stringify({owned_collections:true,export_only:roots}));
run(join(root,'target/emitter/debug/llbc-emit-js-legacy-reference'),[llbc,join(out,'legacy.mjs'),legacyConfig]);copyFileSync(join(stage,'dist/scalar.mjs'),join(out,'scalar.mjs'));
const legacy=await import(pathToFileURL(join(out,'legacy.mjs'))),native=join(out,'native');
run('rustc',['--edition=2024','-C','overflow-checks=on',join(root,'tools/empty_record_native.rs'),'-o',native],rustEnv);
const input=requests.map(([n,a])=>[n,...a].join(' ')).join('\n')+'\n';
const rows=execFileSync(native,[],{input,encoding:'utf8'}).trim().split('\n');assert.equal(rows.length,29);
for(const frontend of ['llbc','aeneas']){
 const input=requests.map(([n,a])=>[roots.indexOf(n),...a].join(' ')).join('\n')+'\n';
 const refs=execFileSync(checker,[frontend,frontend==='aeneas'?doc:llbc,join(out,`${frontend}.json`)],{input,encoding:'utf8'}).trim().split('\n');assert.equal(refs.length,29);
 const parse=row=>['unit','panic'].includes(row)?row:JSON.parse(row);
 requests.forEach(([name,args],i)=>{assert.deepEqual(parse(refs[i]),parse(rows[i]));assert.deepEqual(outcome(modules[frontend][name],args),parse(rows[i]));assert.deepEqual(outcome(legacy[name],args),parse(rows[i]))});
}
checkEmpty(modules.aeneas,modules.llbc);
writeFileSync(join(out,'types.mts'),`import * as a from './aeneas.mjs';import * as b from './llbc.mjs';
for(const m of [a,b]){const u:void=m.unit();const alias:void=m.unit_alias();void u;void alias;const w=m.choose(true,7);const count:number=w.value;void count;const e:{}=w.empty;void e;
// @ts-expect-error Unit is not an empty product result.
const wrong:{}=m.unit();void wrong;
// @ts-expect-error Empty products are not numbers.
const wrongN:number=m.empty();void wrongN;
// @ts-expect-error Factory has no arguments.
m.empty(true);
// @ts-expect-error Record helper is private.
m.preserve(w);
}`);
run('node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(out,'types.mts')]);
console.log('29 nominal empty/Unit cases matched native Rust, both Core/Oxc paths and the legacy emitter; source/byte certificates, wrong-tag forgery and 12 metadata mutation refusals passed.');
