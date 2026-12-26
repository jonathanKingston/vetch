// Actual extracted disjoint local RW/RO source; private observer is test-only.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdtempSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {requireProcessSuccess,requireLeanRejection} from './lean_rejection.mjs';
const [emit,reference,input,native,parent]=process.argv.slice(2);assert(parent,'expected EMIT PRIVATE-REFERENCE FIXTURE.llbc NATIVE STAGE');
const directory=mkdtempSync(join(parent,'disjoint-loans-'));
const sha=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
const hashes=Object.fromEntries([['emit',emit],['reference',reference],['input',input],['native',native],['controller',new URL(import.meta.url)],['fixtureSource',new URL('./llbc_disjoint_loans_fixture.rs',import.meta.url)],['nativeSource',new URL('./llbc_disjoint_loans_native.rs',import.meta.url)],['referenceSource',new URL('../emitter/examples/disjoint-loans-reference.rs',import.meta.url)],['processGuard',new URL('./lean_rejection.mjs',import.meta.url)]].map(([k,p])=>[k,sha(p)]));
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
 const row=[value,false],event=[delta,false];let actual;try{const answer=m.inspectTrusted(row,event);actual={outcome:'ok',answer,value:row[0],begun:row[1],event:event[0],eventBegun:event[1]};}catch(e){assert.equal(e?.constructor,Error);assert.equal(e.message,'Rust panic');actual={outcome:'panic',value:row[0],begun:row[1],event:event[0],eventBegun:event[1]};}
 assert.deepEqual(actual,expected[index]);if(actual.outcome==='ok')assert.equal(m.run(value,delta),actual.answer);else assert.throws(()=>m.run(value,delta),{name:'Error',message:'Rust panic'});assert.equal(actual.begun,true);assert.deepEqual(event,[delta,false]);if(actual.outcome==='panic')assert.equal(actual.value,value);
}
function selected(d){const root=llbcDecls(d.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem?.Ident?.[0]==='run');const rootCall=root.body.Structured.body.statements.find(s=>s.kind.Call).kind.Call;const prepare=llbcDecls(d.translated.fun_decls).find(f=>f?.def_id===rootCall.call.func.Regular.kind.Fun);const body=prepare.body.Structured,statements=body.body.statements;const rw=statements.find(s=>s.kind.Assign?.[1]?.Ref?.kind==='TwoPhaseMut');const shared=statements.filter(s=>s.kind.Assign?.[1]?.Ref?.kind==='Shared');assert(rw&&shared.length===2);const call=statements.find(s=>s.kind.Call).kind.Call;const consume=llbcDecls(d.translated.fun_decls).find(f=>f?.def_id===call.call.func.Regular.kind.Fun);const event=shared[0].kind.Assign[1].Ref.place.kind.Local;const constructor=statements.find(s=>s.kind.Assign?.[0]?.kind.Local===event&&s.kind.Assign[1].Aggregate);assert(constructor);return{root,prepare,consume,body,statements,rw,shared,call,event,constructor};}
const controls=[
 ['same-origin','readonly argument aliases the reserved writable origin',c=>{c.shared[0].kind.Assign[1].Ref.place=structuredClone(c.rw.kind.Assign[1].Ref.place);}],
 ['readonly-fork','readonly argument must reborrow its checked leaf',c=>{c.shared[1].kind.Assign[1].Ref.place=structuredClone(c.shared[0].kind.Assign[1].Ref.place);}],
 ['readonly-before-reservation','readonly argument requires an active writable reservation',c=>{const start=c.statements.indexOf(c.rw),end=c.statements.indexOf(c.shared[1]);const preparation=c.statements.splice(start+1,end-start);c.statements.splice(start,0,...preparation);}],
 ['event-reinitialization','effect during two-phase reservation',c=>{c.statements.splice(c.statements.indexOf(c.rw)+1,0,structuredClone(c.constructor));}],
 ['owner-dead-in-reservation','two-phase borrow died before call',c=>{c.statements.splice(c.statements.indexOf(c.rw)+1,0,{kind:{StorageDead:c.event}});}],
 ['preactivation-overflow','effect during two-phase reservation',c=>{const ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}},constant=v=>({Const:{Untagged:{kind:{Integer:{Unsigned:['U32',v]}},ty}}});const id=c.body.locals.locals.find(l=>l.ty.Untagged.Scalar?.Integer?.Unsigned==='U32'&&l.index>c.body.locals.arg_count).index;c.statements.splice(c.statements.indexOf(c.rw)+1,0,{kind:{StorageLive:id}},{kind:{Assign:[{kind:{Local:id},ty},{BinaryOp:[{Add:'Panic'},constant('4294967295'),constant('1')]}]}});}],
 ['interposed-call','reserved borrow not consumed by immediate call',c=>{
   const ty={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};
   const operand={Const:{Untagged:{kind:{Integer:{Unsigned:['U32','0']}},ty}}};
   c.statements.splice(c.statements.indexOf(c.rw)+1,0,{kind:{Call:{call:{func:{Regular:{kind:{Fun:c.root.def_id},generics:{regions:[],types:[],const_generics:[],trait_refs:[]}}},args:[structuredClone(operand),structuredClone(operand)],safety:'Inherit'},dest:structuredClone(c.call.dest),on_unwind:{statements:[{kind:'UnwindResume'}]}}}});
 }],
 ['readonly-parent-after-call','readonly temporary used after its consuming call',c=>{c.statements.splice(c.statements.findIndex(s=>s.kind.Call)+1,0,{kind:{Borrowck:{FakeRead:structuredClone(c.shared[0].kind.Assign[0])}}});}],
 ['readonly-write','write through shared reference',c=>{const assignments=c.consume.body.Structured.body.statements.filter(s=>s.kind.Assign);const write=assignments.find(s=>s.kind.Assign[0].kind.Projection);const lhs=write.kind.Assign[0];lhs.kind.Projection[0].kind.Projection[0].kind.Local=2;lhs.kind.Projection[0].kind.Projection[0].ty=structuredClone(c.consume.body.Structured.locals.locals.find(l=>l.index===2).ty);}],
 ['shared-parent-retarget','readonly argument aliases the reserved writable origin',c=>{c.shared[1].kind.Assign[1].Ref.place=structuredClone(c.rw.kind.Assign[1].Ref.place);}],
 ['readonly-parent-field-after-call','readonly temporary used after its consuming call',c=>{
   const sourceRead=c.consume.body.Structured.body.statements.map(s=>s.kind.Assign).find(a=>a?.[1]?.Use?.[0]?.Copy?.[0]?.kind?.Projection?.[0]?.kind?.Projection?.[0]?.kind?.Local===2);
   assert(sourceRead);const copy=structuredClone(sourceRead[1]);copy.Use[0].Copy[0].kind.Projection[0].kind.Projection[0]=structuredClone(c.shared[0].kind.Assign[0]);
   c.statements.splice(c.statements.findIndex(s=>s.kind.Call)+1,0,{kind:{Assign:[{kind:{Local:0},ty:structuredClone(c.prepare.signature.output)},copy]}});
 }],
 ['readonly-parent-call-after-call','readonly temporary used after its consuming call',(c,d)=>{
   const identity=structuredClone(c.root);identity.def_id=Math.max(...llbcDecls(d.translated.fun_decls).filter(Boolean).map(f=>f.def_id))+1;identity.item_meta.name.Untagged.elem.Ident[0]='disjoint_identity';identity.signature.inputs=identity.signature.inputs.slice(0,1);
   const old=identity.body.Structured.locals.locals;identity.body.Structured.locals={arg_count:1,locals:[structuredClone(old.find(l=>l.index===0)),structuredClone(old.find(l=>l.index===1))]};
   const ty=structuredClone(c.prepare.signature.output),place=id=>({kind:{Local:id},ty});identity.body.Structured.body.statements=[{kind:{StorageLive:0}},{kind:{Assign:[place(0),{Use:[{Move:place(1)},'Yes']}]}},{kind:{StorageDead:1}},{kind:'Return'}];d.translated.fun_decls.push({Ok: identity});
   const shared=structuredClone(c.shared[0].kind.Assign[0]);const base={kind:{Projection:[shared,'Deref']},ty:structuredClone(c.shared[0].kind.Assign[1].Ref.place.ty)};
   const field={kind:{Projection:[base,{Field:[null,0]}]},ty};
   c.statements.splice(c.statements.findIndex(s=>s.kind.Call)+1,0,{kind:{Call:{call:{func:{Regular:{kind:{Fun:identity.def_id},generics:{regions:[],types:[],const_generics:[],trait_refs:[]}}},args:[{Move:field}],safety:'Inherit'},dest:place(0),on_unwind:{statements:[{kind:'UnwindResume'}]}}}});
 }],
 ['readonly-live-reset','reborrow requires initialized reference',c=>{c.statements.splice(c.statements.indexOf(c.shared[1]),0,{kind:{StorageLive:c.shared[0].kind.Assign[0].kind.Local}});}],
 ['reconstructed-local','disjoint owned record must have one fresh construction',c=>{const replacement=structuredClone(c.constructor);replacement.kind.Assign[1].Aggregate[1]=[{Const:{Untagged:{kind:{Integer:{Unsigned:['U32','0']}},ty:structuredClone(c.prepare.signature.output)}}},{Const:{Untagged:{kind:{Bool:false},ty:{Untagged:{Scalar:'Bool'}}}}}];c.statements.splice(c.statements.indexOf(c.rw),0,replacement);}],
 ['call-region','storage call region instantiation mismatch',c=>{c.call.call.func.Regular.generics.regions[1].Body=999;}],
 ['missing-pointer-metadata','borrow requires explicit unit pointer metadata',c=>{delete c.shared[0].kind.Assign[1].Ref.ptr_metadata;}],
 ['callee-unsafe','storage plan requires explicit safe Rust ABI',c=>{c.consume.signature.is_unsafe=true;}],
 ['unknown-unwind-local','nontrivial unwind effects',c=>{c.call.on_unwind.statements.unshift({kind:{StorageDead:999}});}],
 ['unwind-write','nontrivial unwind effects',c=>{c.call.on_unwind.statements.unshift(structuredClone(c.constructor));}],
 ['missing-traits','record source requires explicit trait implementation metadata',(_c,d)=>{delete d.translated.trait_impls;}],
];
const refusals=[];
for(const [label,reason,modify] of controls){const doc=structuredClone(source);modify(selected(doc),doc);assert.notDeepEqual(doc,source);const path=join(directory,label+'.llbc'),out=join(directory,label+'.mjs'),types=out.replace(/\.mjs$/,'.d.mts');writeFileSync(path,JSON.stringify(doc));assert(!existsSync(out)&&!existsSync(types));const r=run(emit,['llbc',path,manifest,out]);writeFileSync(join(directory,label+'.stderr'),r.stderr??'');requireLeanRejection(r,label,'scalar unit refused: '+reason);assert.equal(r.stdout,'');assert.equal(r.stderr.trim(),'scalar unit refused: '+reason);assert(!existsSync(out)&&!existsSync(types));refusals.push({label,reason,inputSha256:sha(path),status:r.status,signal:r.signal,pairedAbsent:true});}
const publicManifest=join(directory,'public-ref.json');writeFileSync(publicManifest,JSON.stringify({roots:['prepare'],exports:[{name:'prepare',function:0}],boundary:'checked_rust_scalars'}));const pub=join(directory,'public-ref.mjs');const r=run(emit,['llbc',input,publicManifest,pub]);requireLeanRejection(r,'public reference','storage plan refuses public or returned references');assert.equal(r.stdout,'');assert(!existsSync(pub)&&!existsSync(pub.replace(/\.mjs$/,'.d.mts')));refusals.push({label:'public-reference',status:r.status,signal:r.signal,pairedAbsent:true});
writeFileSync(join(directory,'report.json'),JSON.stringify({scope:'Actual fresh flat same-nominal Rust fixture with two-phase writable reservation and fresh disjoint local Shared/deref-reborrow argument. No public App/reference ABI, arbitrary aliases, composite storage or Snapshot host wire; source/heap/TypeFacts bridge remains open.',hashes,manifestSha256:sha(manifest),outputHashes:{js:sha(output),declarations:sha(output.replace(/\.mjs$/,'.d.mts')),privateTestAdapter:sha(exposed)},cases,expected,privateFunction:metadata.privateFunction,refusals,processRows:rows},null,2)+'\n');
console.log('LLBC DISJOINT LOANS PASS '+JSON.stringify({directory,sourceRows:cases.length,panics:expected.filter(r=>r.outcome==='panic').length,refusals:refusals.length}));
