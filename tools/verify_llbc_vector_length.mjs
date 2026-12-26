// Actual extracted Rust fixture, native/Core/Oxc parity; no public Vec/ref input ABI.
import { llbcDecls } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdtempSync,existsSync} from 'node:fs';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {requireProcessSuccess,requireLeanRejection} from './lean_rejection.mjs';
const [emit,check,input,native,parent,wasm]=process.argv.slice(2);
assert(parent,'expected EMIT CHECK FIXTURE.llbc NATIVE STAGE');
const directory=mkdtempSync(join(parent,'vector-length-'));
const sha=p=>createHash('sha256').update(readFileSync(p)).digest('hex');
const hash=Object.fromEntries([['emit',emit],['check',check],['input',input],['native',native],['controller',new URL(import.meta.url)],['fixtureSource',new URL('./llbc_vector_length_fixture.rs',import.meta.url)],['nativeSource',new URL('./llbc_vector_length_native.rs',import.meta.url)],['processGuard',new URL('./lean_rejection.mjs',import.meta.url)]].map(([k,p])=>[k,sha(p)]));
const source=JSON.parse(readFileSync(input,'utf8'));
const processRows=[];
function run(command,args,options={}) {const result=spawnSync(command,args,{encoding:'utf8',timeout:30000,...options});processRows.push({command:[command,...args],status:result.status,signal:result.signal,stdout:result.stdout,stderr:result.stderr});return result;}
const n=run(native,[]);requireProcessSuccess(n,'native vector-length fixture');assert.equal(n.stderr,'');
const expected=n.stdout.trim().split('\n').map(JSON.parse);
assert.deepEqual(expected,[{length:0,values:[]},{length:0,tasks:[]}]);
if(wasm){hash.wasm=sha(wasm);hash.wasmSource=sha(new URL("./llbc_vector_length_wasm.rs",import.meta.url));const {instance}=await WebAssembly.instantiate(readFileSync(wasm),{});assert.equal(instance.exports.scalar_length(),0);assert.equal(instance.exports.record_length(),0);}
const positives=[];
for (const [index,root] of ['local_length','record_length'].entries()) {
 const manifest=join(directory,root+'.json'),output=join(directory,root+'.mjs');
 writeFileSync(manifest,JSON.stringify({roots:[root],exports:[{name:root,function:0}],boundary:'checked_rust_scalars'}));
 const emitted=run(emit,['llbc',input,manifest,output]);requireProcessSuccess(emitted,root+' emit');assert.equal(emitted.stdout,'');assert.equal(emitted.stderr,'');
 assert(existsSync(output));assert(existsSync(output.replace(/\.mjs$/,'.d.mts')));
 const reference=run(check,['llbc',input,manifest],{input:'0\n'});requireProcessSuccess(reference,root+' Core');assert.equal(reference.stderr,'');assert.deepEqual(JSON.parse(reference.stdout),expected[index]);
 const module=await import(pathToFileURL(output));const a=module[root](),b=module[root]();assert.deepEqual(a,expected[index]);assert.deepEqual(b,expected[index]);assert.notEqual(a,b);assert.notEqual(a[index?'tasks':'values'],b[index?'tasks':'values']);
 positives.push({root,output,jsSha256:sha(output),declarationsSha256:sha(output.replace(/\.mjs$/,'.d.mts')),expected:expected[index]});
}
const manifest=join(directory,'local_length.json');
function selected(document){const root=llbcDecls(document.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem?.Ident?.[0]==='local_length');const body=root.body.Structured;const statements=body.body.statements;const borrow=statements.find(s=>s.kind.Assign?.[1]?.Ref);const call=statements[statements.indexOf(borrow)+1].kind.Call;const callee=llbcDecls(document.translated.fun_decls).find(d=>d?.def_id===call.call.func.Regular.kind.Fun);const transfer=statements.find(s=>s.kind.Assign?.[1]?.Use?.[0]?.Move);const drops=statements.filter(s=>s.kind.Drop);return {root,body,statements,borrow,call,callee,transfer,drops};}
const controls=[
 ['foreign-signature','Vec::len declaration identity or signature mismatch',c=>{c.callee.signature.is_unsafe=true;}],
 ['foreign-src','Vec::len declaration identity or signature mismatch',c=>{c.callee.src='Normal';}],
 ['foreign-path','scalar Core refuses generic calls',c=>{c.callee.item_meta.name.Untagged.elem.Ident[0]='fake_len';}],
 ['wrong-allocator','Vec::len call instantiation mismatch',c=>{c.call.call.func.Regular.generics.types[1]=c.call.call.func.Regular.generics.types[0];}],
 ['wrong-element','Vec::len call instantiation mismatch',c=>{c.call.call.func.Regular.generics.types[0]=c.call.call.func.Regular.generics.types[1];}],
 ['unknown-region','Vec::len region out of scope',c=>{c.call.call.func.Regular.generics.regions[0].Body=999;}],
 ['loan-region','Vec loan destination or region mismatch',c=>{c.borrow.kind.Assign[0].ty.Untagged.Ref[0].Body=999;}],
 ['mutable-loan','Vec::len requires an immutable vector borrow',c=>{c.borrow.kind.Assign[1].Ref.kind='Mut';}],
 ['pointer-metadata','Vec loan requires exact unit pointer metadata',c=>{c.borrow.kind.Assign[1].Ref.ptr_metadata.Const.Untagged.kind.Adt[1]=[1];}],
 ['not-adjacent','Vec loan must be immediately consumed by len',c=>{c.statements.splice(c.statements.indexOf(c.borrow)+1,0,{kind:{StorageLive:0}});}],
 ['missing-dead','Vec loan escapes or is not consumed exactly once',c=>{c.statements.splice(c.statements.indexOf(c.borrow)+2,1);}],
 ['escape','Vec loan escapes or is not consumed exactly once',c=>{c.statements.splice(c.statements.indexOf(c.borrow)+3,0,{kind:{Borrowck:{FakeRead:structuredClone(c.borrow.kind.Assign[0])}}});}],
 ['copy-loan','Vec::len requires one moved shared loan',c=>{c.call.call.args[0]={Copy:[c.call.call.args[0].Move,null]};}],
 ['unwind-write','Vec::len refuses other unwind effects',c=>{c.call.on_unwind.statements.unshift(structuredClone(c.transfer));}],
 ['unwind-glue','unknown conditional Vec drop glue',c=>{c.call.on_unwind.statements[0].kind.Drop.fn_ptr.kind.Fun=999999;}],
 ['unwind-region','Vec::len cleanup region out of scope',c=>{c.call.on_unwind.statements[0].kind.Drop.fn_ptr.generics.regions[0].Body=999;}],
 ['transfer-mode','owned Vec transfer requires an exact move',c=>{c.transfer.kind.Assign[1].Use[1]='No';}],
 ['duplicate-transfer','owned Vec requires exactly one fresh transfer',c=>{c.statements.splice(c.statements.indexOf(c.transfer)+1,0,structuredClone(c.transfer));}],
 ['copied-transfer','conditional Vec drop is not proved vacuous after one record move',c=>{const use=c.transfer.kind.Assign[1].Use;use[0]={Copy:[use[0].Move,null]};}],
 ['transfer-extra-read','owned Vec reads moved source',c=>{c.statements.splice(c.statements.indexOf(c.transfer)+1,0,{kind:{Borrowck:{FakeRead:structuredClone(c.transfer.kind.Assign[1].Use[0].Move)}}});}],
 ['transfer-not-fresh','owned Vec transfer has an extra use or alias',c=>{c.statements.splice(c.statements.indexOf(c.transfer),0,{kind:{Borrowck:{FakeRead:structuredClone(c.transfer.kind.Assign[0])}}});}],
 ['live-drop','owned Vec transfer drops live ownership or has invalid order',c=>{const drop=c.drops.find(s=>s.kind.Drop.place.kind.Local===c.transfer.kind.Assign[1].Use[0].Move.kind.Local);c.statements.splice(c.statements.indexOf(drop),1);c.statements.splice(c.statements.indexOf(c.transfer),0,drop);}],
 ['drop-twice','owned Vec transfer repeats a drop',c=>{c.statements.splice(c.statements.indexOf(c.drops[0])+1,0,structuredClone(c.drops[0]));}],
];
const negatives=[];
for (const [label,reason,change] of controls){
 const document=structuredClone(source),context=selected(document);change(context);assert.notDeepEqual(document,source,label+' mutation must change input');
 const path=join(directory,label+'.llbc'),output=join(directory,label+'.mjs'),types=output.replace(/\.mjs$/,'.d.mts');writeFileSync(path,JSON.stringify(document));assert(!existsSync(output)&&!existsSync(types));
 const result=run(emit,['llbc',path,manifest,output]);
 writeFileSync(join(directory,label+'.stderr'),result.stderr??'');
 requireLeanRejection(result,label,'scalar unit refused: '+reason);assert.equal(result.stdout,'');assert.equal(result.stderr.trim(),'scalar unit refused: '+reason);assert(!existsSync(output)&&!existsSync(types));
 negatives.push({label,reason,inputSha256:sha(path),status:result.status,signal:result.signal,pairedOutputsAbsent:true});
}
writeFileSync(join(directory,'report.json'),JSON.stringify({scope:'Fresh extracted Rust empty scalar/record vectors versus native/Core/Oxc; nonempty semantics tested separately with handbuilt Core. No App/ref/mutation/Listener/public-vector-input admission.',inputHashes:hash,positives,negatives,processRows},null,2)+'\n');
console.log('LLBC VECTOR LENGTH PASS '+JSON.stringify({directory,positives:positives.length,refusals:negatives.length}));
