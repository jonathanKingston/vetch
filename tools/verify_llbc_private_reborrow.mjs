// Actual extracted private closed-record source; private observer is test-only.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdtempSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {requireProcessSuccess,requireLeanRejection} from './lean_rejection.mjs';
const [emit,reference,input,native,parent]=process.argv.slice(2);assert(parent,'expected EMIT PRIVATE-REFERENCE FIXTURE.llbc NATIVE STAGE');
const directory=mkdtempSync(join(parent,'private-reborrow-'));
const sha=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
const hashes=Object.fromEntries([['emit',emit],['reference',reference],['input',input],['native',native],['controller',new URL(import.meta.url)],['fixtureSource',new URL('./llbc_private_reborrow_fixture.rs',import.meta.url)],['nativeSource',new URL('./llbc_private_reborrow_native.rs',import.meta.url)],['referenceSource',new URL('../emitter/examples/private-reborrow-reference.rs',import.meta.url)],['processGuard',new URL('./lean_rejection.mjs',import.meta.url)]].map(([k,p])=>[k,sha(p)]));
const source=JSON.parse(readFileSync(input,'utf8'));
const manifest=join(directory,'unit.json');writeFileSync(manifest,JSON.stringify({roots:['run'],exports:[{name:'run',function:0}],boundary:'checked_rust_scalars'}));
const rows=[];function run(command,args,options={}){const r=spawnSync(command,args,{encoding:'utf8',timeout:30000,...options});rows.push({command:[command,...args],status:r.status,signal:r.signal,stdout:r.stdout,stderr:r.stderr});return r;}
const output=join(directory,'unit.mjs');const emitResult=run(emit,['llbc',input,manifest,output]);requireProcessSuccess(emitResult,'private source emission');assert.equal(emitResult.stdout,'');assert.equal(emitResult.stderr,'');assert(existsSync(output)&&existsSync(output.replace(/\.mjs$/,'.d.mts')));
const cases=[];for(const a of [0,1,0xfffffffe,0xffffffff])for(const b of [0,1,0xfffffffe,0xffffffff])cases.push([a,b]);let seed=0x61932042;for(let i=0;i<64;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;const a=seed;seed=(Math.imul(seed,1664525)+1013904223)>>>0;cases.push([a,seed]);}
const text=cases.map(c=>c.join(' ')).join('\n')+'\n';
const n=run(native,[],{input:text});requireProcessSuccess(n,'native private heap observer');assert.equal(n.stderr,'');const expected=n.stdout.trim().split('\n').map(JSON.parse);assert.equal(expected.length,cases.length);
const c=run(reference,[input,manifest],{input:text});requireProcessSuccess(c,'source Core heap observer');assert.equal(c.stderr,'');const core=c.stdout.trim().split('\n').map(JSON.parse);const metadata=core.shift();assert.deepEqual(core,expected);assert(Number.isSafeInteger(metadata.privateFunction));
const code=readFileSync(output,'utf8');const names=[...code.matchAll(/function ([$\w]+_kernel)\(/g)].map(m=>m[1]);assert.equal(names.length,metadata.functionCount);assert(names[metadata.privateFunction]);
// Canonical private row exposure exists only in this separate test module.
const exposed=join(directory,'unit-test-only.mjs');writeFileSync(exposed,code+'\nexport { '+names[metadata.privateFunction]+' as inspectTrusted };\n');const m=await import(pathToFileURL(exposed));
for(const [index,[value,delta]] of cases.entries()){
 const row=[value,false];let actual;try{const answer=m.inspectTrusted(row,delta);actual={outcome:'ok',answer,value:row[0],begun:row[1]};}catch(e){assert.equal(e?.constructor,Error);assert.equal(e.message,'Rust panic');actual={outcome:'panic',value:row[0],begun:row[1]};}
 assert.deepEqual(actual,expected[index]);if(actual.outcome==='ok')assert.equal(m.run(value,delta),actual.answer);else assert.throws(()=>m.run(value,delta),{name:'Error',message:'Rust panic'});assert.equal(actual.begun,true);if(actual.outcome==='panic')assert.equal(actual.value,value);
}
function selected(d){const root=llbcDecls(d.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem?.Ident?.[0]==='run');const forward=llbcDecls(d.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem?.Ident?.[0]==='forward');const body=root.body.Structured;const statements=body.body.statements;const borrows=statements.filter(s=>s.kind.Assign?.[1]?.Ref);assert.equal(borrows.length,2);const call=statements.find(s=>s.kind.Call).kind.Call;const forwarded=forward.body.Structured.body.statements.find(s=>s.kind.Call).kind.Call;const member=llbcDecls(d.translated.fun_decls).find(f=>f?.def_id===forwarded.call.func.Regular.kind.Fun);assert(member?.item_meta.is_local&&member.src.InherentImpl);return{root,forward,member,body,statements,borrows,call,forwarded};}
function endOwner(c,marker='StorageDead'){
 const owned=c.borrows[0].kind.Assign[1].Ref.place;
 const owner=owned.kind.Local;assert(Number.isSafeInteger(owner));
 const parent=structuredClone(c.borrows[0].kind.Assign[0]);
 const end=c.statements.findIndex(s=>s.kind.StorageDead===owner);assert(end>=0);c.statements.splice(end,1);
 const at=c.statements.findIndex(s=>s.kind.Call)+1;c.statements.splice(at,0,{kind:{[marker]:owner}});
 const field={kind:{Projection:[{kind:{Projection:[parent,'Deref']},ty:structuredClone(owned.ty)},{Field:[null,0]}]},ty:structuredClone(c.root.signature.output)};
 return {at,field};
}
const controls=[
 ['owner-dead-read','storage reference outlives its owned local',c=>{const {at,field}=endOwner(c);c.statements.splice(at+1,0,{kind:{Assign:[{kind:{Local:0},ty:structuredClone(c.root.signature.output)},{Use:[{Move:field},'Yes']}]}});}],
 ['owner-dead-write','storage reference outlives its owned local',c=>{const {at,field}=endOwner(c);c.statements.splice(at+1,0,{kind:{Assign:[field,{Use:[{Const:{Untagged:{kind:{Integer:{Unsigned:['U32','0']}},ty:structuredClone(c.root.signature.output)}}},'Yes']}]}});}],
 ['owner-restart-read','storage reference outlives its owned local',c=>{const {at,field}=endOwner(c,'StorageLive');c.statements.splice(at+1,0,{kind:{Assign:[{kind:{Local:0},ty:structuredClone(c.root.signature.output)},{Use:[{Move:field},'Yes']}]}});}],
 ['owner-dead-reborrow','storage reference outlives its owned local',c=>{const {at}=endOwner(c);c.statements.splice(at+1,0,structuredClone(c.borrows[1]),{kind:{Call:structuredClone(c.call)}});}],
 ['owner-dead-call-read','storage reference outlives its owned local',(c,d)=>{
   const {at,field}=endOwner(c),identity=structuredClone(c.root);identity.def_id=Math.max(...llbcDecls(d.translated.fun_decls).filter(Boolean).map(f=>f.def_id))+1;identity.item_meta.name.Untagged.elem.Ident[0]='lifetime_identity';identity.signature.inputs=identity.signature.inputs.slice(0,1);
   const locals=c.body.locals.locals;identity.body.Structured.locals={arg_count:1,locals:[structuredClone(locals.find(l=>l.index===0)),structuredClone(locals.find(l=>l.index===1))]};identity.body.Structured.body.statements=[{kind:{StorageLive:0}},{kind:{Assign:[{kind:{Local:0},ty:structuredClone(c.root.signature.output)},{Use:[{Move:{kind:{Local:1},ty:structuredClone(c.root.signature.output)}},'Yes']}]}},{kind:{StorageDead:1}},{kind:'Return'}];d.translated.fun_decls.push({Ok: identity});
   c.statements.splice(at+1,0,{kind:{Call:{call:{func:{Regular:{kind:{Fun:identity.def_id},generics:{regions:[],types:[],const_generics:[],trait_refs:[]}}},args:[{Move:field}],safety:'Inherit'},dest:{kind:{Local:0},ty:structuredClone(c.root.signature.output)},on_unwind:{statements:[{kind:'UnwindResume'}]}}}});
 }],
 ['competing-base','storage admission refuses competing loans',c=>{c.borrows[1].kind.Assign[1].Ref.place=structuredClone(c.borrows[0].kind.Assign[1].Ref.place);}],
 ['shared-upgrade','borrow kind/access mismatch',c=>{c.borrows[1].kind.Assign[1].Ref.kind='Shared';}],
 ['metadata-missing','borrow requires explicit unit pointer metadata',c=>{delete c.borrows[0].kind.Assign[1].Ref.ptr_metadata;}],
 ['metadata-nonunit','borrow metadata must be the exact unit constant',c=>{c.borrows[0].kind.Assign[1].Ref.ptr_metadata.Const.Untagged.kind.Adt[1]=[1];}],
 ['call-region','storage call region instantiation mismatch',c=>{c.call.call.func.Regular.generics.regions[0].Body=999;}],
 ['body-regions','storage admission requires body region metadata',c=>{delete c.body.bound_body_regions;}],
 ['signature-region','storage signature has unknown region binder',c=>{c.forward.signature.inputs[0].Untagged.Ref[0].Var.Free=999;}],
 ['call-generic-extra','storage call region instantiation mismatch',c=>{c.call.call.func.Regular.generics.extra=[];}],
 ['unsafe-callee','storage plan requires explicit safe Rust ABI',c=>{c.member.signature.is_unsafe=true;}],
 ['wrong-abi','storage plan requires explicit safe Rust ABI',c=>{c.forward.signature.abi='C';}],
 ['mixed-source','storage inherent path and Self identity mismatch',c=>{c.member.src.extra=true;}],
 ['short-path','storage inherent path and Self identity mismatch',c=>{c.member.item_meta.name.Untagged.parent=null;}],
 ['non-ident-normal-path','storage normal callee must have a plain declaration path',c=>{c.forward.item_meta.name.Untagged.parent.Untagged.elem={Builtin:['Closure',0]};}],
 ['wrong-impl-path','storage inherent path and Self identity mismatch',c=>{llbcPath(c.member.item_meta.name).at(-2).Impl.Ty.skip_binder.Untagged.Adt.id=999;}],
 ['nominal-call','private call argument mismatch',(c,d)=>{const original=c.forward.signature.inputs[0].Untagged.Ref[1].Untagged.Adt.id;const other=structuredClone(llbcDecls(d.translated.type_decls).find(t=>t?.def_id===original));other.def_id=Math.max(...llbcDecls(d.translated.type_decls).filter(Boolean).map(t=>t.def_id))+1;other.item_meta.name.Untagged.elem.Ident[0]='OtherRecord';d.translated.type_decls.push({Ok: other});c.forward.signature.inputs[0].Untagged.Ref[1].Untagged.Adt.id=other.def_id;}],
 ['wrong-arity','private call arity mismatch',c=>{c.call.call.args.pop();}],
 ['ref-copy','storage plan requires explicit reference moves',c=>{c.call.call.args[0]={Copy:[c.call.call.args[0].Move,null]};}],
 ['unknown-unwind-local','nontrivial unwind effects',c=>{c.call.on_unwind.statements.unshift({kind:{StorageDead:999}});}],
 ['unwind-write','nontrivial unwind effects',c=>{c.call.on_unwind.statements.unshift(structuredClone(c.statements.find(s=>s.kind.Assign?.[1]?.Aggregate)));}],
 ['parent-dead','two-phase borrow died before call',c=>{const id=c.borrows[0].kind.Assign[0].kind.Local;c.statements.splice(c.statements.findIndex(s=>s.kind.Call),0,{kind:{StorageDead:id}});}],
 ['reserved-field-read','reservation allows only local/constant scalar preparation',c=>{const copy=c.statements.find(s=>s.kind.Assign?.[1]?.Use);const field=structuredClone(c.borrows[0].kind.Assign[1].Ref.place);const ty=structuredClone(copy.kind.Assign[0].ty);const projection={kind:{Projection:[field,{Field:[null,0]}]},ty};const prep=structuredClone(copy);prep.kind.Assign[1].Use[0]={Move:projection};c.statements.splice(c.statements.findIndex(s=>s.kind.Call),0,prep);}],
 ['recursive','storage admission refuses recursive capability calls',c=>{c.forwarded.call.func.Regular.kind.Fun=c.forward.def_id;}],
 ['missing-traits','record source requires explicit trait implementation metadata',(_c,d)=>{delete d.translated.trait_impls;}],
 ['selected-trait','trait/destructor implementations on admitted records require separate lowering',(c,d)=>{const row=llbcDecls(d.translated.trait_impls).find(r=>r?.methods?.length===0);row.impl_trait.generics.types[0]=structuredClone(c.root.body.Structured.locals.locals.find(l=>l.name==='app').ty);}],
 ['opaque-trait-self','opaque trait Self may apply to admitted record',(_c,d)=>{const row=llbcDecls(d.translated.trait_impls).find(r=>r?.methods?.length===0);row.impl_trait.generics.types[0]={Untagged:{TypeVar:{Free:0}}};}],
 ['omitted-trait-methods','record source refuses unknown trait implementation source/method metadata',(_c,d)=>{delete llbcDecls(d.translated.trait_impls).find(r=>r?.methods?.length===0).methods;}],
];
const refusals=[];
for(const [label,reason,modify] of controls){const doc=structuredClone(source);modify(selected(doc),doc);assert.notDeepEqual(doc,source);const path=join(directory,label+'.llbc'),out=join(directory,label+'.mjs'),types=out.replace(/\.mjs$/,'.d.mts');writeFileSync(path,JSON.stringify(doc));assert(!existsSync(out)&&!existsSync(types));const r=run(emit,['llbc',path,manifest,out]);writeFileSync(join(directory,label+'.stderr'),r.stderr??'');requireLeanRejection(r,label,'scalar unit refused: '+reason);assert.equal(r.stdout,'');assert.equal(r.stderr.trim(),'scalar unit refused: '+reason);assert(!existsSync(out)&&!existsSync(types));refusals.push({label,reason,inputSha256:sha(path),status:r.status,signal:r.signal,pairedAbsent:true});}
const publicManifest=join(directory,'public-ref.json');writeFileSync(publicManifest,JSON.stringify({roots:['forward'],exports:[{name:'forward',function:0}],boundary:'checked_rust_scalars'}));const pub=join(directory,'public-ref.mjs');const r=run(emit,['llbc',input,publicManifest,pub]);requireLeanRejection(r,'public reference','storage plan refuses public or returned references');assert.equal(r.stdout,'');assert(!existsSync(pub)&&!existsSync(pub.replace(/\.mjs$/,'.d.mts')));refusals.push({label:'public-reference',status:r.status,signal:r.signal,pairedAbsent:true});
writeFileSync(join(directory,'report.json'),JSON.stringify({scope:'Actual closed flat-record LLBC source plus fixture-only native/Core/private-JS observers. No public App/ref ABI, Event preparation, callbacks, recursive capabilities, nested records or lifetime/source/heap preservation theorem.',hashes,manifestSha256:sha(manifest),outputHashes:{js:sha(output),declarations:sha(output.replace(/\.mjs$/,'.d.mts')),privateTestAdapter:sha(exposed)},cases,expected,retainedOriginalRefusals:27,ownerLifetimeRefusals:5,privateFunction:metadata.privateFunction,refusals,processRows:rows},null,2)+'\n');
console.log('LLBC PRIVATE REBORROW PASS '+JSON.stringify({directory,sourceRows:cases.length,panics:expected.filter(r=>r.outcome==='panic').length,refusals:refusals.length}));
