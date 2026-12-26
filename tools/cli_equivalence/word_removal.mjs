// Checked Vec<u32> transfers and removals, including failures after mutation.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireLeanRejection} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(x=>resolve(x));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
const profile=load(join(build,'package/package.json'));
assert.equal(hash(app),profile.reviewed);
assert.equal(hash(direct),profile.standalone);
const file=name=>join(out,name);
const options=['--edition=2024','-C','overflow-checks=on'];
const source='tools/cli_equivalence/word_removal.rs';
const names=['transfer','take','shift','second'];
const report={source:hash(source),old:hash(old),candidate:hash(app),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const contracts=new Contracts(out);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,24);
const panic={name:'Error',message:'Rust panic'};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function stable(api,name) {
  for(const [v,first,after,second,rest] of rows) {
    const array=[...v];
    if(name==='transfer') {
      assert.equal(api[name](array),array);
      assert.deepEqual(array,v);
    } else {
      const expected=name==='second'?second:first;
      if(expected===null) assert.throws(()=>api[name](array),panic);
      else assert.equal(api[name](array),expected);
      // The reference consumes a by-value array in place as well.
      assert.deepEqual(array,name==='second'?rest:after);
    }
  }
  for(const bad of [undefined,[true],[-1],Array(1),[1n],new Uint32Array(0)]) {
    assert.throws(()=>api[name](bad),invalid);
  }
  const frozen=Object.freeze([0,1]);
  if(name==='transfer') assert.equal(api[name](frozen),frozen);
  else {
    assert.throws(()=>api[name](frozen),TypeError);
    assert(Object.is(api[name]([-0,-0]),-0));
  }
}
function history(api,name,mode,cut) {
  const token={},trace=[],data=[5,7,9];
  let lengths=0;
  function step(...items) {
    trace.push(items);
    if(trace.length===cut) throw token;
  }
  const receiver=new Proxy(data,{
    get(target,k,r) {
      step('get',k);
      if(k==='length'&&++lengths===5&&mode==='shrink') return 0;
      if(k==='splice'&&mode==='method') return function(index,count) {
        assert.equal(this,receiver);
        assert.equal(count,1);
        step('invoke',index);
        const [v]=data.splice(index,count);
        step('stored');
        return {get 0(){step('read');return v+1;}};
      };
      return Reflect.get(target,k,r);
    },
    has(t,k){step('has',k);return Reflect.has(t,k);},
    set(t,k,v){step('set',k,v);return Reflect.set(t,k,v);},
    deleteProperty(t,k){step('delete',k);return Reflect.deleteProperty(t,k);},
  });
  let result;
  try {
    result=api[name](receiver);
    if(name==='transfer') {assert.equal(receiver,result);result='same';}
  } catch(e) {
    if(e===token) result='injected';
    else {assert.equal(e.name,panic.name);assert.equal(e.message,panic.message);result='bounds';}
  }
  if(cut) assert.equal(result,'injected');
  else if(name==='transfer') assert.equal(lengths,4);
  else if(mode==='shrink') {
    assert.equal(result,'bounds');
    assert.equal(trace.some(([,k])=>k==='splice'),false);
  } else if(mode==='method') {
    assert.equal(lengths,5);
    assert.equal(result,name==='second'?8:6);
    assert.deepEqual(trace.slice(-3),[['invoke',name==='second'?1:0],['stored'],['read']]);
  }
  return {trace,result,data};
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const selected=selection==='all'?names:[selection],id=width+'-'+selection;
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const js=s=>file(id+'-'+s+'.mjs');
    for(const [label,exe] of [['old',old],['shared',app],['standalone',direct],['repeat',app]]) {
      const dest=js(label);
      absent(pair(dest));
      const p=run(exe,[input,dest,config],{PATH:''});
      assert.equal(success(p,id+' '+label),'');
      assert.equal(p.stderr,'');
    }
    matchPair(js('repeat'),js('shared'));
    matchPair(js('standalone'),js('shared'));
    const before=await moduleAt(js('old')),after=await moduleAt(js('shared'));
    contracts.compare(await contracts.surface(js('old'),selected),await contracts.surface(js('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    for(const name of selected) {
      stable(before,name);
      stable(after,name);
      report.native+=rows.length;
      for(const mode of name==='transfer'?['move']:['native','shrink','method']) {
        const ref=history(before,name,mode);
        assert.deepEqual(history(after,name,mode),ref);
        report.histories++;
        for(let cut=1;cut<=ref.trace.length;cut++) {
          assert.deepEqual(history(after,name,mode,cut),history(before,name,mode,cut));
          report.cuts++;
        }
      }
      if(name!=='transfer') for(const api of [before,after]) {
        const outer=[5,6], nested=[1,2], token={};
        outer.splice=function(i,n) {
          assert.equal(this,outer);
          assert.equal(api[name](nested),name==='second'?2:1);
          Array.prototype.splice.call(this,i,n);
          throw token;
        };
        assert.throws(()=>api[name](outer),e=>e===token);
        assert.deepEqual([...outer],name==='second'?[5]:[6]);
        assert.deepEqual(nested,name==='second'?[1]:[2]);
      }
    }
    report.pairs[id]={input:digest,legacy:artifacts(js('old')),shared:artifacts(js('shared'))};
  }
  const before=await moduleAt(file(width+'-all-old.mjs'));
  const after=await moduleAt(file(width+'-all-shared.mjs'));
  const malformed=api=>{
    const v=[4];
    v.splice=function(){this.length=0;return [false];};
    try {return api.take(v);} finally {assert.equal(v.length,0);}
  };
  assert.equal(malformed(before),false);
  assert.throws(()=>malformed(after),invalid);
  const flow='word vector move, borrow or result mismatch';
  const receiver='expected a closed word vector receiver';
  const cleanup='word vector release or unwind mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [name,label,reason,change] of [
    ['transfer','move',flow,(_,s)=>{s[1].Assign[1].Use[0].Move.kind.Local=0;}],
    ['transfer','drop',cleanup,(_,s)=>{s[2].Drop.place.kind.Local=0;}],
    ['transfer','effect',cleanup,(_,s)=>{s[2].Drop.on_unwind.statements.pop();}],
    ['transfer','storage',flow,(_,s)=>{s[3].StorageDead=0;}],
    ['shift','writable',receiver,d=>{d.signature.inputs[0].Untagged.Ref[2]='Shared';}],
    ['shift','capture',flow,(_,s)=>{s[2].Assign[1].Ref.place.kind.Projection[0].kind.Local=0;}],
    ['shift','borrow',flow,(_,s)=>{s[2].Assign[1].Ref.kind='Shared';}],
    ['shift','allocator',call,(_,s)=>{s[3].Call.call.func.Regular.generics.types[1].Untagged.Adt.id=999;}],
    ['shift','callee',call,(_,s)=>{s[3].Call.call.func.Regular.kind.Fun=999;}],
    ['shift','method','Vec::remove declaration identity or signature mismatch',(_,s,t)=>{
      t.fun_decls[s[3].Call.call.func.Regular.kind.Fun].Ok.item_meta.name.Untagged.elem.Ident[0]='swap_remove';
    }],
    ['shift','retire',cleanup,(_,s)=>{s[3].Call.on_unwind.statements.pop();}],
    ['take','return',call,(_,s)=>{s[3].Call.dest.kind.Local=1;}],
    ['take','release',cleanup,(_,s)=>{s[5].Drop.place.kind.Local=2;}],
    ['take','panic',cleanup,(_,s)=>{s[3].Call.on_unwind.statements.shift();}],
    ['second','index',call,(_,s)=>{s[3].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='01';}],
  ]) {
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    change(decl,decl.body.Structured.body.statements.map(step=>step.kind),doc.translated);
    const id=width+'-bad-'+name+'-'+label;
    const js=file(id+'.mjs'),src=save(file(id+'.llbc'),doc);
    refusal(run(app,[src,js,file(width+'-'+name+'.json')],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveWordVectors.lean'));
const state='bindStep guard fun _ t => (.ok receiver, t)';
assert.equal(model.split(state).length,2);
const changed=save(file('LostState.lean'),model.replace(state,'fun s => bindStep guard (fun _ _ => (.ok receiver, s)) s'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'stale transfer');
save(file('LostState.log'),log);
const errors=[...log.matchAll(/\.lean:(\d+):\d+: error: (.*)/g)];
assert.deepEqual(errors.map(x=>x[2]),['unsolved goals']);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'transfer_identity');
assert.equal(log.match(/⊢ s = t/g)?.length,1);
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,30);
assert.equal(report.native,384);
save(file('report.json'),report);
console.log('Vector removal and transfer',report.native,'native comparisons,',report.histories,'histories,',
  report.cuts,'exception cuts,',report.refused.length,'refusals');
