// Same Charon documents, independent reference executable, no hosted authority.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {requireLeanRejection} from '../lean_rejection.mjs';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-standalone');
const strict=join(build,'package/llbc-emit-js-shared');
assert.equal(hash(app),load(join(build,'package/package.json')).standalone);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/word_fields.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,16);
const report={source:hash(source),oracle:hash(old),candidate:hash(app),pairs:{},observations:0,invalid:0,refused:[],cuts:0,histories:0};
const names=['change','swap','add_one','owned','increment'];
function emit(binary,input,config,output) {
  absent(pair(output));
  const proc=run(binary,[input,output,config],{PATH:''});
  assert.equal(success(proc,output),'');
  assert.equal(proc.stderr,'');
  return artifacts(output);
}
function reject(id,input,config,reason,bin=app) {
  const output=file(id+'.mjs');
  absent(pair(output));
  refusal(run(bin,[input,output,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(output));
  report.refused.push(id);
}
const panic={name:'Error',message:'Rust panic'};
const malformed={name:'TypeError',message:'Invalid Rust value'};
const range={name:'RangeError',message:'Expected a Rust u32'};
const takesWord=name=>!['swap','add_one'].includes(name);
function native(api,name) {
  for(const [x,k,set,left,right,read,stepPanic,one,incPanic,both,y] of rows) {
    const p={x,y:9};
    if(name==='change') {
      assert.equal(api.change(p,k),undefined);
      assert.deepEqual(p,{x:set,y:9});
    } else if(name==='swap'){
      p.x=set;
      assert.equal(api.swap(p),undefined);
      assert.deepEqual(p,{x:left,y:right});
    } else if(name==='owned') {
      assert.equal(api.owned(p,k),read);
      // By-value Rust consumes the input. The original JS caller can still
      // observe the write through another reference to the same object.
      assert.deepEqual(p,{x:read,y:9});
    } else {
      const increment=name==='increment';
      const call=()=>increment?api.increment(p,k):api.add_one(p);
      if(increment?incPanic:stepPanic) assert.throws(call,panic);
      else assert.equal(call(),increment?both:one);
      assert.deepEqual(p,{x:increment?both:one,y:increment?y:9});
    }
  }
  for(const item of [null,[],{},Object.create({x:1,y:2}),{x:'1',y:0},{x:0,y:2**32}])
    assert.throws(()=>api[name](item,1),malformed);
  if(takesWord(name)) {
    const p={x:12,y:13};
    assert.throws(()=>api[name](p,-1),range);
    assert.deepEqual(p,{x:12,y:13});
  }
}
function observe(api,name,mode,cut=0) {
  const events=[],fault={},target={x:mode==='overflow'?0xffffffff:3,y:11};
  const counts={x:0,y:0};
  function mark(...e) {
    events.push(e);
    if(events.length===cut) throw fault;
  }
  const proxy=new Proxy(target,{
    getOwnPropertyDescriptor(obj,k){
      mark('own',k);return Reflect.getOwnPropertyDescriptor(obj,k);
    },
    get(obj,k){
      mark('get',k);
      const n=++counts[k];
      if(mode==='late' && n===4) return -1;
      return mode==='moving'?obj[k]+n:obj[k];
    },
    set(obj,k,v){
      mark('set',k,v);
      obj[k]=mode==='moving'?v+4:v;
      return true;
    }
  });
  let result;
  try{result={value:api[name](proxy,mode==='bad-arg'?-1:7)};}
  catch(e){
    if(e===fault) result={interrupted:true};
    else {
      assert([Error,TypeError,RangeError].includes(e.constructor));
      result={name:e.name,message:e.message};
    }
  }
  if(cut) assert(result.interrupted);
  return {events,result,target};
}
function compare(before,after,name) {
  native(before,name); native(after,name);
  report.observations+=rows.length;
  for(const mode of ['stable','moving','overflow',...(takesWord(name)?['bad-arg']:[])]) {
    const expected=observe(before,name,mode);
    assert.deepEqual(observe(after,name,mode),expected);
    assert.deepEqual(expected.events.slice(0,8),
      ['x','y'].flatMap(k=>[['own',k],['get',k],['get',k],['get',k]]));
    if(name==='owned'&&mode==='moving'){
      assert.deepEqual(expected.result,{value:15});
      assert.equal(expected.target.x,11);
    }
    if(name==='increment'&&mode==='overflow'){
      assert.deepEqual(expected.result,panic);
      assert.deepEqual(expected.target,{x:0xffffffff,y:7});
    }
    report.histories++;
    for(let cut=1;cut<=expected.events.length;cut++) {
      assert.deepEqual(observe(after,name,mode,cut),observe(before,name,mode,cut));
      report.cuts++;
    }
  }
  if(name==='owned') {
    assert.deepEqual(observe(before,name,'late').result,{value:-1});
    assert.deepEqual(observe(after,name,'late').result,range);
  }
}
const bad='expected a closed scalar field update';
const slot='invalid word update storage or value';
const operand='invalid word update operand or Copy evidence';
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection, selected=selection==='all'?names:[selection];
    const path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    emit(app,input,config,path('again'));
    matchPair(path('shared'),path('again'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
    for(const name of selected) compare(a,b,name);
    report.pairs[id]={input:digest,legacy,shared};
    if(selection!=='all') {
      const reason=selection==='owned'?'unsupported shared public signature':'storage plan refuses public or returned references';
      reject(id+'-strict',input,config,reason,strict);
      const bare=save(file(id+'-bare.json'),{export_only:selected});
      reject(id+'-bare',input,bare,reason);
    }
  }
  for(const [name,label,reason,change] of [
    ['swap','borrow',bad,d=>{d.signature.inputs[0].Untagged.Ref[0].Var.Free=1;}],
    ['swap','binder',bad,d=>{d.generics.regions[0].late_bound=false;}],
    ['swap','region',bad,d=>{d.body.Structured.bound_body_regions=1;}],
    ['swap','copy',operand,(d,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=1e6;}],
    ['swap','uninitialized',slot,(d,s)=>{s[3].Borrowck.FakeRead.kind.Local=4;}],
    ['change','receiver',slot,(d,s)=>{s[3].Assign[0].kind.Projection[0].kind.Projection[0].kind.Local=2;}],
    ['change','field',slot,(d,s)=>{s[3].Assign[0].kind.Projection[1].Field[1]=99;}],
    ['change','reused',slot,(d,s)=>{s[4].StorageDead=2;}],
    ['change','duplicate',bad,d=>{const s=d.body.Structured.body.statements;s[1].id=s[2].id;}],
    ['add_one','wrapping',operand,(d,s)=>{s[2].Assign[1].BinaryOp[0].Add='Wrap';}],
    ['add_one','forged-constant',operand,(d,s)=>{s[2].Assign[1].BinaryOp[2].Const.Untagged.kind.Integer.Unsigned[1]='4294967296';}],
    ['add_one','stale',slot,(d,s)=>{s[4].Assign[1].Use[0].Copy[0]=s[2].Assign[0];}],
    ['increment','duplicate-read',slot,(d,s)=>{s[9].Assign[1].Use[0].Move.kind.Local=3;}],
    ['increment','post-return',slot,d=>{const s=d.body.Structured.body.statements;[s[9],s[11]]=[s[11],s[9]];}],
  ]){
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    change(decl,decl.body.Structured.body.statements.map(s=>s.kind));
    const id=width+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-'+name+'.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
// Keep the state before the setter as a deliberate incorrect translation.
// Each expected failure must be a proof diagnostic in the right theorem.
const model=read(join(root,'proof/LiveWordFields.lean'));
const step="=> next a s'";
assert.equal(model.split(step).length,2);
const filePath=save(file('Early.lean'),model.replace(step,"=> let _ := s'; next a s"));
const check=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,filePath]);
const log=requireLeanRejection(check,'stale receiver state');
save(file('Early.log'),log);
const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
const expected=['after_store','overflow_after_store','stable_reload','live_result'];
assert.deepEqual(errors.map(e=>{
  const prefix=model.split('\n').slice(0,Number(e[1])).join('\n');
  return [...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
}),expected);
assert(errors[0][2]==='unsolved goals' && log.includes('⊢ load s = load after'));
assert(errors[1][2]==='unsolved goals' && log.includes('⊢ s = after'));
// The same stale state breaks two different equalities. Keep each
// diagnostic tied to its own theorem and to the expected receiver.
for (const i of [2,3]) assert(errors[i][2].startsWith('Tactic `rfl` failed'));
const reload=log.slice(errors[2].index,errors[3].index);
assert(reload.includes('x (old, sibling)') && reload.includes('((x, sibling), Except.ok x)'));
assert(log.slice(errors[3].index).includes('update setter getter 7 3 = (11, Except.ok 15)'));
assert.equal(Object.keys(report.pairs).length,12);
assert.equal(report.refused.length,48);
save(file('report.json'),report);
console.log('Live field updates',report.observations,'native comparisons,',report.histories,'histories,',
  report.cuts,'exception prefixes and',report.refused.length,'refusals');
