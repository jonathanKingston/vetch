// Actual fresh Rust → LLBC → shared Core → Oxc, with native and legacy controls.
import { llbcDecls, llbcPath } from './llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {readFileSync,writeFileSync,mkdirSync,copyFileSync,existsSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import {checkLoops} from './loop_checks.mjs';
import {requireLoopRefusal,requireReferenceStepLimit} from './loop_rejection_checks.mjs';
import {requireAbsent} from './record_rejection_checks.mjs';
const [stage,root,bundle]=process.argv.slice(2).map(x=>resolve(x));
const hash=file=>createHash('sha256').update(readFileSync(file)).digest('hex');
const refusals=[];
function recordRejection(label,args,result,input,outputs=[]){
 refusals.push({label,args,inputHash:input?hash(input):null,status:result.status,signal:result.signal,error:result.error?String(result.error):null,stdout:result.stdout,stderr:result.stderr,artifacts:outputs.map(path=>({path,exists:existsSync(path)}))});
 writeFileSync(join(stage,'loop-refusals.json'),JSON.stringify({scope:'Fresh extracted LLBC mutations; reference fuel exhaustion is not a Rust trap or a termination proof.',sourceHash:hash(llbc),emitterHash:hash(emit),checkerHash:hash(checker),cases:refusals},null,2)+'\n');
}
function run(command,args,input){const r=spawnSync(command,args,{cwd:root,input,encoding:'utf8'});assert.equal(r.status,0,`${command}: ${r.stderr}`);return r.stdout;}
const llbc=join(stage,'loops.llbc'),manifest=join(stage,'loops-manifest.json');
const output=join(stage,'loops.mjs'),legacy=join(stage,'loops-legacy.mjs'),native=join(stage,'loops-native');
const emit=join(root,'target/emitter/debug/scalar-unit-emit'),checker=join(root,'target/emitter/debug/scalar-unit-check');
copyFileSync(join(stage,'dist/scalar.mjs'),join(stage,'scalar.mjs'));
const roots=['rotate','calls','initialized','nested','classify','ignored','record','endless'];
const arities=[3,2,1,2,2,2,2];
run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',`--dest-file=${llbc}`,'--','--crate-name=loop_source','--crate-type=lib','--edition=2024','-C','overflow-checks=on','tools/loop_fixture.rs']);
writeFileSync(manifest,JSON.stringify({roots,exports:roots.map((name,functionId)=>({name,function:functionId})),boundary:'checked_rust_scalars'}));
run(emit,['llbc',llbc,manifest,output]);
run(join(root,'target/emitter/debug/llbc-emit-js-legacy-reference'),[llbc,legacy,join(root,'bindings.json')]);
run('rustc',['--edition=2024','-C','overflow-checks=on','tools/loop_native.rs','-o',native]);
const requests=[];
for(let id=0;id<arities.length;id++)for(const n of [0,1,2,3,7,16])for(const a of [0,1,7,2147483648,4294967294,4294967295])requests.push({id,n,a,b:9});
const nativeRows=run(native,[],requests.map(({id,n,a,b})=>[id,n,a,b].join(' ')).join('\n')+'\n').trim().split('\n');
const referenceRows=run(checker,['llbc',llbc,manifest],requests.map(({id,n,a,b})=>[id,...[n,a,b].slice(0,arities[id])].join(' ')).join('\n')+'\n').trim().split('\n');
assert.equal(nativeRows.length,requests.length);
const canonical=value=>value&&typeof value==='object'?JSON.stringify(value,Object.keys(value).sort()):JSON.stringify(value);
const normalize=row=>row==='panic'||row==='unit'?row:canonical(JSON.parse(row));
assert.deepEqual(referenceRows.map(normalize),nativeRows.map(normalize));
const bounded=spawnSync(checker,['llbc',llbc,manifest],{cwd:root,input:'7\n',encoding:'utf8'});
recordRejection('reference-budget',['llbc',llbc,manifest],bounded,llbc);requireReferenceStepLimit(bounded);
assert.deepEqual(run(native,[],'0 100000 7 9\n0 100001 7 9\n').trim().split('\n'),['7','9']);
const rows=requests.map((r,i)=>({...r,result:nativeRows[i]}));
for(const file of [output,legacy])checkLoops(await import(pathToFileURL(file)),rows);
// Mutate actual extracted control and definite-initialization evidence. Refused
// inputs may not leave an output module behind.
const source=JSON.parse(readFileSync(llbc,'utf8'));
function u32Switch(data){let found;walk(data,x=>{if(!found&&x.Switch?.data?.branches?.some(b=>b[0]?.Untagged?.kind?.Integer))found=x.Switch.data});assert(found);return found;}

function walk(x,fn){if(!x||typeof x!=='object')return;fn(x);for(const value of Object.values(x))walk(value,fn);}
for(const [name,mutate] of [
 ['bad-continue',data=>{let done=false;walk(data,x=>{if(!done&&Object.hasOwn(x,'Continue')){x.Continue=999;done=true;}});assert(done)}],
 ['bad-break',data=>{let done=false;walk(data,x=>{if(!done&&Object.hasOwn(x,'Break')){x.Break=999;done=true;}});assert(done)}],
 ['duplicate-tag',data=>{const s=u32Switch(data);s.branches[1][0]=structuredClone(s.branches[0][0])}],
 ['missing-fallback',data=>{u32Switch(data).fallback=null}],
 ['unknown-arm',data=>{u32Switch(data).branches[0][1]=999}],
 ['wide-tag',data=>{u32Switch(data).branches[0][0].Untagged.kind.Integer.Unsigned[1]='4294967296'}],
 ['uninitialized',data=>{const f=llbcDecls(data.translated.fun_decls).find(f=>f&&llbcPath(f.item_meta.name).some(p=>JSON.stringify(p).includes('rotate')));let done=false;walk(f.body,x=>{if(!done&&x.Use&&x.Use[0]?.Move){x.Use[0].Move.kind={Local:0};done=true;}});assert(done)}],
]){
 const data=structuredClone(source);mutate(data);const input=join(stage,`${name}.llbc`),out=join(stage,`${name}.mjs`);writeFileSync(input,JSON.stringify(data));
 const outputs=[out,out.replace(/\.mjs$/,'.d.mts')];requireAbsent(outputs,name);
 const args=['llbc',input,manifest,out];const result=spawnSync(emit,args,{cwd:root,encoding:'utf8'});
 recordRejection(name,args,result,input,outputs);
 const reasons={'bad-continue':'loop jump has no target','bad-break':'loop jump has no target','duplicate-tag':'duplicate u32 switch tag','missing-fallback':'u32 switch requires fallback','unknown-arm':'unknown or unselected u32 switch branch','wide-tag':'invalid u32 switch tag','uninitialized':'uninitialized record/scalar local'};
 requireLoopRefusal(result,name,'scalar unit refused: '+reasons[name],outputs);
}
writeFileSync(join(stage,'loops-types.mts'),`import * as m from './loops.mjs';
const n:number=m.rotate(1,2,3);
const state:{value:number,enabled:boolean}=m.record(1,n);
const unit:void=m.ignored(1,state.value);
// @ts-expect-error Boolean cannot enter a u32 loop counter
m.rotate(true,2,3);
// @ts-expect-error record result has no unrelated fields
state.missing;
// @ts-expect-error unit result is not numeric
const wrong:number=m.ignored(1,2);
void unit;
`);
run('node',[join(root,'node_modules/typescript/bin/tsc'),'--noEmit','--strict','--module','NodeNext',join(stage,'loops-types.mts')]);
const fixture=join(root,'target/browser-fixtures/llbc-loops');mkdirSync(fixture,{recursive:true});
copyFileSync(join(stage,'scalar.mjs'),join(fixture,'scalar.mjs'));
copyFileSync(output,join(fixture,'shared.mjs'));copyFileSync(legacy,join(fixture,'legacy.mjs'));writeFileSync(join(fixture,'cases.json'),JSON.stringify(rows));
console.log(`${rows.length} fresh LLBC loop cases matched native Rust, Core/Oxc and the legacy emitter; nested targets, initialization, calls, records and boundary checks passed.`);
