// Compare immutable Charon inputs through both packaged modes and the
// separately built original emitter. Keep each receiver and its committed writes.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(x=>resolve(x));
const oracle=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
const pkg=load(join(build,'package/package.json'));
assert.equal(hash(app),pkg.reviewed);
assert.equal(hash(direct),pkg.standalone);
mkdirSync(out);
const file=n=>join(out,n);
const types=new Contracts(out);
const source='tools/cli_equivalence/ordered_pushes.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const native=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(native.length,12);
const names=['append','reorder','repeat','four'];
const report={oracle:hash(oracle),candidate:hash(app),source:hash(source),pairs:{},native:0,cuts:0,histories:0,refused:[]};

function checkNative(api) {
  for(const [x,y,z,a,b,c,d] of native) {
    for(const [name,start,args,want] of [
      ['append',[z],[x,y],a],['reorder',[x],[x,y],b],
      ['repeat',[],[x!==0],c],['four',[y],[x,y,z],d],
    ]) {
      assert.equal(api[name](start,...args),undefined);
      assert.deepEqual(start,want);
    }
  }
  const v=[5];
  for(const bad of [-1,1n,null,'2',2**32,NaN]) {
    assert.throws(()=>api.four(v,3,4,bad),{name:'RangeError',message:'Expected a Rust u32'});
    assert.deepEqual(v,[5]);
  }
  assert.throws(()=>api.repeat([],0),{name:'TypeError',message:'Expected a Rust bool'});
  assert.throws(()=>api.append([false],1,2),{name:'TypeError',message:'Invalid Rust value'});
}

// A getter may replace the method, re-enter on this same array, or fail
// on the next lookup. A method may throw after it already mutated storage.
function replay(api,mode,cut) {
  const values=[7],events=[],token={};
  let generation=0;
  function event(...site) {events.push(site);if(events.length===cut) throw token;}
  const receiver=new Proxy(values,{
    get(t,k,r) {
      event('get',String(k));
      if(k!=='push') return Reflect.get(t,k,r);
      const i=++generation;
      if(i===2&&mode==='nested') {
        assert.equal(api.append(receiver,88,99),undefined);
        event('return',i);
      }
      return function(value) {
        assert.equal(this,receiver);
        event('call',i,value);
        Array.prototype.push.call(this,value);
        event('committed',i);
        return {valueOf(){assert.fail('read push result');}};
      };
    },
    set(t,k,v) {event('set',String(k),v);return Reflect.set(t,k,v);},
  });
  try {
    assert.equal(api.reorder(receiver,4,5),undefined);
    return {events,values};
  }catch(e) {
    assert.equal(e,token);
    return {events,values,injected:true};
  }
}
function checkLive(a,b) {
  for(const mode of ['direct','nested']) {
    const expected=replay(a,mode);
    assert.deepEqual(expected.values,mode==='direct'?[7,5,4,5]:[7,5,88,99,4,5]);
    // Three guard observations and six events per push. The nested
    // call checks both elements now present, adds two pushes and returns.
    assert.equal(expected.events.length,mode==='direct'?21:39);
    assert.deepEqual(replay(b,mode),expected);
    report.histories++;
    for(let cut=1;cut<=expected.events.length;cut++) {
      const prefix=replay(a,mode,cut);
      assert.equal(prefix.injected,true);
      assert.deepEqual(replay(b,mode,cut),prefix);
      report.cuts++;
    }
  }
}

function emit(bin,input,config,js) {
  absent(pair(js));
  const proc=run(bin,[input,js,config],{PATH:''});
  assert.equal(success(proc,js),'');
  assert.equal(proc.stderr,'');
  return artifacts(js);
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection,selected=selection==='all'?names:[selection];
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const path=s=>file(id+'-'+s+'.mjs');
    const legacy=emit(oracle,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    for(const [bin,mode] of [[app,'repeat'],[direct,'direct']]) {
      emit(bin,input,config,path(mode));
      matchPair(path('shared'),path(mode));
    }
    types.compare(await types.surface(path('old'),selected),await types.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    if(selection==='all') {
      const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
      checkNative(a);checkNative(b);
      report.native+=4*native.length;
      checkLive(a,b);
    }
    report.pairs[id]={input:digest,legacy,shared};
  }
  const flow='word vector move, borrow or result mismatch';
  const receiver='expected a closed word vector receiver';
  const cleanup='word vector release or unwind mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [name,label,reason,change] of [
    ['append','unwind',cleanup,(_,s)=>{s[14].Call.on_unwind.statements.shift();}],
    ['append','earlier-cleanup',cleanup,(_,s)=>{s[6].Call.on_unwind.statements.at(-1).kind='Return';}],
    ['append','borrow',flow,(_,s)=>{s[11].Assign[1].Ref.kind='Shared';}],
    ['append','receiver',call,(_,s)=>{s[14].Call.call.args[0]=s[6].Call.call.args[0];}],
    ['append','stale',call,(_,s)=>{s[14].Call.call.args[1]=s[6].Call.call.args[1];}],
    ['append','unused',flow,(_,s)=>{s[13].Assign[1].Use[0].Copy[0].kind.Local=2;}],
    ['append','forged-copy',flow,(_,s,get)=>{s[13].Assign[1].Use[0].Copy[1]=get('repeat')[5].Assign[1].Use[0].Copy[1];}],
    ['append','local',flow,(_,s)=>{s[13].Assign[1].Use[0].Copy[0].kind.Local=6;}],
    ['append','method-region',call,(_,s)=>{s[14].Call.call.func.Regular.generics.regions=[{Body:7}];}],
    ['append','destination',call,(_,s)=>{s[14].Call.dest=s[6].Call.dest;}],
    ['append','argument-type',receiver,d=>{d.signature.inputs[2]={Untagged:{Scalar:'Bool'}};}],
    ['append','binder',receiver,d=>{d.generics.regions[0].late_bound=false;}],
    ['repeat','retire',flow,(_,s)=>{s[16].StorageDead=1;}],
    ['reorder','return',flow,(_,s)=>{s[28].Assign[0].kind.Local=10;}],
    ['four','middle-cleanup',cleanup,(_,s)=>{s[24].Call.on_unwind.statements[0].kind.StorageDead=3;}],
    ['four','wrong-instantiation','Vec::push call instantiation mismatch',(_,s)=>{s[15].Call.call.func.Regular.generics.types[0]={Untagged:{Scalar:'Bool'}};}],
  ]) {
    const doc=load(input);
    const find=n=>{
      const defs=llbcDecls(doc.translated.fun_decls).filter(d=>d?.item_meta.is_local&&d.item_meta.name.Untagged.elem.Ident?.[0]===n);
      assert.equal(defs.length,1);
      return defs[0];
    };
    const get=n=>find(n).body.Structured.body.statements.map(step=>step.kind);
    change(find(name),get(name),get);
    const id=width+'-bad-'+name+'-'+label;
    const mutated=save(file(id+'.llbc'),doc),js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[mutated,js,file(width+'-all.json')],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
types.check();
const model=read(join(root,'proof/LiveWordVectors.lean'));
const forged=save(file('Rollback.lean'),model+`
open LiveWordVectors
def appendStep (x : Nat) : Step (List Nat) Bool Unit :=
  fun s => if x = 2 then (.error true, s ++ [x]) else (.ok (), s ++ [x])
theorem rollback : pushes appendStep [1,2,3] [] = (.error true, []) := by rfl
`);
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,forged]),'ordered push rollback');
save(file('Rollback.log'),log);
const errors=[...log.matchAll(/Rollback\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
assert(read(forged).split('\n')[Number(errors[0][1])-1].startsWith('theorem rollback'));
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,32);
assert.equal(report.histories,4);
assert.equal(report.cuts,120);
save(file('report.json'),report);
console.log('Ordered pushes',report.native,'native comparisons',report.histories,'histories',report.cuts,'exception cuts',report.refused.length,'refusals');
