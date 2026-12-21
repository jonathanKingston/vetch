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
const source='tools/cli_equivalence/push_remove.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const native=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(native.length,12);
const names=['update','multiple','flag','number','real'];
const report={oracle:hash(oracle),candidate:hash(app),source:hash(source),pairs:{},native:0,cuts:0,histories:0,refused:[]};

function checkNative(api) {
  for(const [x,y,p,a,q,b,r,c,s,d,t,e] of native) {
    for(const [name,start,args,value,want] of [
      ['update',[y],[x],p,a],['multiple',[x,y],[x,y],q,b],
      ['flag',[false],[x!==0],r,c],['number',[-2147483648],[x|0],s,d],
      ['real',[1.5],[x+0.5],t,e],
    ]) {
      assert.equal(api[name](start,...args),value);
      assert.deepEqual(start,want);
    }
  }
  const v=[5];
  for(const bad of [-1,1n,null,'2',2**32,NaN]) {
    assert.throws(()=>api.multiple(v,3,bad),{name:'RangeError',message:'Expected a Rust u32'});
    assert.deepEqual(v,[5]);
  }
  assert.throws(()=>api.flag(v,true),{name:'TypeError',message:'Invalid Rust value'});
  assert.deepEqual(v,[5]);
  const flag=[];
  assert.throws(()=>api.flag(flag,true),{name:'Error',message:'Rust panic'});
  assert.deepEqual(flag,[true]);
  const real=[-0];
  assert.equal(api.real(real,NaN),-0);
  assert.deepEqual(real,[NaN]);
}

// Failed getters and throws after a mutation must leave the exact same
// prefix committed. Re-entry uses the same receiver and its new contents.
function history(api,mode,cut) {
  const values=[7],events=[],token={};
  let pushes=0,entered=false;
  function point(...site) {events.push(site);if(events.length===cut)throw token;}
  const receiver=new Proxy(values,{
    get(t,k,r) {
      point('get',String(k));
      if(k==='length'&&mode==='short'&&pushes===3)return 1;
      if(k==='push')return function(x) {
        assert.equal(this,receiver);
        point('push',x);
        t.push(x);
        pushes++;
        point('pushed',x);
      };
      if(k!=='splice')return Reflect.get(t,k,r);
      if(mode==='nested'&&!entered) {
        entered=true;
        assert.equal(api.update(receiver,99),7);
        point('resumed');
      }
      return function(i,n) {
        assert.equal(this,receiver);
        point('splice',i,n);
        const a=t.splice(i,n);
        point('removed',...a);
        return new Proxy(a,{get(v,key){point('result',String(key));return v[key];}});
      };
    },
  });
  try {
    const result=api.multiple(receiver,4,5);
    return {events,values,result};
  } catch(e) {
    if(e===token)return {events,values,injected:true};
    assert.equal(mode,'short');
    assert.equal(e.constructor,Error);
    assert.equal(e.message,'Rust panic');
    return {events,values,panic:true};
  }
}
function checkLive(a,b) {
  for(const mode of ['direct','nested','short']) {
    const expected=history(a,mode);
    if(mode==='short') {
      assert.equal(expected.panic,true);
      assert.deepEqual(expected.values,[7,5,4,5]);
      assert(!expected.events.some(s=>s[1]==='splice'));
    }else{
      assert.equal(expected.result,mode==='nested'?5:4);
      assert.deepEqual(expected.values,mode==='nested'?[5,4,99]:[7,5,5]);
    }
    assert.deepEqual(history(b,mode),expected);
    report.histories++;
    for(let cut=1;cut<=expected.events.length;cut++) {
      const prefix=history(a,mode,cut);
      assert.equal(prefix.injected,true);
      assert.deepEqual(history(b,mode,cut),prefix);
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
      report.native+=5*native.length;
      checkLive(a,b);
    }
    report.pairs[id]={input:digest,legacy,shared};
  }
  const flow='word vector move, borrow or result mismatch';
  const receiver='expected a closed word vector receiver';
  const cleanup='word vector release or unwind mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [name,label,reason,change] of [
    ['update','push-unwind',cleanup,(_,s)=>{s[6].Call.on_unwind.statements.shift();}],
    ['update','remove-unwind',cleanup,(_,s)=>{s[12].Call.on_unwind.statements.at(-1).kind='Return';}],
    ['update','borrow',flow,(_,s)=>{s[11].Assign[1].Ref.kind='Shared';}],
    ['update','stale',call,(_,s)=>{s[12].Call.call.args[0]=s[6].Call.call.args[0];}],
    ['update','release',flow,(_,s)=>{s[8].StorageDead=6;}],
    ['update','literal',call,(_,s)=>{s[12].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[0]='U32';}],
    ['update','wide',call,(_,s)=>{s[12].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='4294967296';}],
    ['update','limit',call,(_,s)=>{s[12].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='4294967295';}],
    ['update','allocator',call,(_,s)=>{s[12].Call.call.func.Regular.generics.types[1]=s[12].Call.call.func.Regular.generics.types[0];}],
    ['update','method-region',call,(_,s)=>{s[12].Call.call.func.Regular.generics.regions=[{Body:7}];}],
    ['update','destination',call,(_,s)=>{s[12].Call.dest=s[6].Call.dest;}],
    ['update','argument-type',receiver,d=>{d.signature.inputs[1]={Untagged:{Scalar:'Bool'}};}],
    ['update','binder',receiver,d=>{d.generics.regions[0].late_bound=false;}],
    ['multiple','retire',flow,(_,s)=>{s[31].StorageDead=1;}],
    ['multiple','middle-cleanup',cleanup,(_,s)=>{s[15].Call.on_unwind.statements[0].kind.StorageDead=2;}],
    ['flag','wrong-instantiation',call,(_,s)=>{s[12].Call.call.func.Regular.generics.types[0]={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};}],
  ]) {
    const doc=load(input);
    const find=n=>{
      const defs=llbcDecls(doc.translated.fun_decls).filter(d=>d?.item_meta.is_local&&d.item_meta.name.Untagged.elem.Ident?.[0]===n);
      assert.equal(defs.length,1);
      return defs[0];
    };
    const get=n=>find(n).body.Structured.body.statements.map(step=>step.kind);
    const original=JSON.stringify(doc);
    change(find(name),get(name));
    assert.notEqual(JSON.stringify(doc),original,label);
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
def pushOne (x : Nat) : Step (List Nat) Bool Unit := fun s => (.ok (),s ++ [x])
def sizeNow : Step (List Nat) Bool Nat := fun s => (.ok s.length,s)
def pop (_ : Nat) : Step (List Nat) Bool Nat := fun s => (.ok 1, s.tail)
def first (x : Nat) : Step (List Nat) Bool Nat := fun s => (.ok x, s)
theorem rollback : pushRemove pushOne [1] sizeNow pop first true 1 [] = (.error true, []) := by rfl
`);
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,forged]),'push then remove rollback');
save(file('Rollback.log'),log);
const errors=[...log.matchAll(/Rollback\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
assert(read(forged).split('\n')[Number(errors[0][1])-1].startsWith('theorem rollback'));
assert.equal(Object.keys(report.pairs).length,12);
assert.equal(report.refused.length,32);
assert.equal(report.histories,6);
assert.equal(report.cuts,130);
save(file('report.json'),report);
console.log('Push then remove',report.native,'native comparisons',report.histories,'histories',report.cuts,'exception cuts',report.refused.length,'refusals');
