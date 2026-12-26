// Live caller arrays, fresh pinned extractions, independent production oracle.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireLeanRejection} from '../lean_rejection.mjs';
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
const source='tools/cli_equivalence/word_vectors.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,30);
const report={oracle:hash(old),candidate:hash(app),source:hash(source),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const names=['first','third','append','extend'];
const invalid={name:'TypeError',message:'Invalid Rust value'};
const panic={name:'Error',message:'Rust panic'};
const isRead=name=>name==='first'||name==='third';

function test(api,name) {
  for(const [values,x,a,b,after] of rows) {
    const array=[...values];
    if(isRead(name)) {
      const expected=name==='first'?a:b;
      if(expected===null) assert.throws(()=>api[name](array),panic);
      else assert.equal(api[name](array),expected);
      assert.deepEqual(array,values);
    } else {
      assert.equal(api[name](array,x),name==='append'?array:undefined);
      assert.deepEqual(array,after);
    }
  }
  for(const bad of [null,{},'word',new Uint32Array(1),[-1],[2**32],[true],[0,1n],Array(1)])
    assert.throws(()=>api[name](bad,0),invalid);
  if(isRead(name)) assert(Object.is(api[name]([-0,0,-0]),-0));
  else {
    const a=[];
    for(const bad of [null,1n,-1,1.5,2**32])
      assert.throws(()=>api[name](a,bad),{name:'RangeError',message:'Expected a Rust u32'});
    assert.equal(a.length,0);
    api[name](a,-0);
    assert(Object.is(a[0],-0));
    assert.throws(()=>api[name](Object.freeze([1]),3),TypeError);
  }
}

function history(api,name,mode,cut) {
  const trace=[], fault={}, data=[3,5,7];
  function mark(...state) {trace.push(state);if(trace.length===cut) throw fault;}
  let n=0;
  const array=new Proxy(data,{
    get(target,k,receiver) {
      mark('get',k);
      if(k==='length') {
        n++;
        if(mode==='shrink'&&n===5) return 0;
        if(mode==='grow'&&n===1) return 0;
      }
      if(k==='push'&&mode==='method') return function(x) {
        assert.equal(this,array);
        mark('before',x);
        target.push(x);
        mark('after',x);
        return {custom:true};
      };
      if(['0','1','2'].includes(k)&&mode==='fresh') return ++target[k];
      return Reflect.get(target,k,receiver);
    },
    set(target,k,value) {mark('set',k,value);return Reflect.set(target,k,value);},
  });
  let result;
  try {
    result=isRead(name)?api[name](array):api[name](array,23);
    if(name==='append') {assert.equal(result,array);result='same';}
    if(name==='extend') assert.equal(result,undefined);
  } catch(e) {
    if(e===fault) result='injected';
    else {assert.equal(e.name,panic.name);assert.equal(e.message,panic.message);result='bounds';}
  }
  if(cut) assert.equal(result,'injected');
  return {trace,data,result};
}

function emit(bin,input,config,js) {
  absent(pair(js));
  const p=run(bin,[input,js,config],{PATH:''});
  assert.equal(success(p,js),'');
  assert.equal(p.stderr,'');
  return artifacts(js);
}
function reject(id,input,config,reason,bin=app) {
  const js=file(id+'.mjs');
  absent(pair(js));
  refusal(run(bin,[input,js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
  report.refused.push(id);
}

for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection, selected=selection==='all'?names:[selection];
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const path=s=>file(id+'-'+s+'.mjs');
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    emit(app,input,config,path('repeat'));
    matchPair(path('shared'),path('repeat'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const left=await moduleAt(path('old')),right=await moduleAt(path('shared'));
    for(const name of selected) {
      test(left,name);test(right,name);
      report.native+=rows.length;
      for(const mode of isRead(name)?['fresh','shrink','grow']:['native','method']) {
        const expected=history(left,name,mode);
        assert.deepEqual(history(right,name,mode),expected);
        report.histories++;
        for(let i=1;i<=expected.trace.length;i++) {
          assert.deepEqual(history(right,name,mode,i),history(left,name,mode,i));
          report.cuts++;
        }
      }
    }
    report.pairs[id]={input:digest,legacy,shared};
    reject(id+'-strict',input,config,isRead(selected[0])?
      'wire Vec::index requires exact shared usize and Global allocator instantiation':
      'Vec::len requires an immutable vector borrow',strict);
  }
  const before=await moduleAt(file(width+'-all-old.mjs'));
  const after=await moduleAt(file(width+'-all-shared.mjs'));
  const late=()=>{let n=0;return new Proxy([2],{get:(a,k)=>k==='0'&&++n===2?-1:a[k]});};
  assert.equal(before.first(late()),-1);
  assert.throws(()=>after.first(late()),invalid);
  for(const api of [before,after]) {
    const nested=[];
    const outer=[0];
    outer.push=function(x){assert.equal(this,outer);api.extend(nested,x+1);this[0]=x;};
    assert.equal(api.append(outer,10),outer);
    assert.equal(outer[0],10);
    assert.deepEqual(nested,[11]);
  }
  const flow='word vector move, borrow or result mismatch';
  const receiver='expected a closed word vector receiver';
  const cleanup='word vector release or unwind mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [name,label,reason,change] of [
    ['first','witness',call,(_,s)=>{s[4].Call.call.func.Regular.generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id=999;}],
    ['first','receiver',call,(_,s)=>{s[4].Call.call.args[0].Move.kind.Local=2;}],
    ['first','index',call,(_,s)=>{s[4].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='00';}],
    ['first','limit',call,(_,s)=>{s[4].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='4294967295';}],
    ['first','target','unknown word vector Index',(_,s)=>{s[4].Call.call.func.Regular.kind.Fun=999;}],
    ['first','copy',flow,(_,s)=>{s[5].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['first','borrow',flow,(_,s)=>{s[3].Assign[1].Ref.kind='TwoPhaseMut';}],
    ['first','drop',cleanup,(_,s)=>{s[8].Drop.place.kind.Local=2;}],
    ['first','panic',cleanup,(_,s)=>{s[4].Call.on_unwind.statements[0].kind.Drop.on_unwind.statements.at(-1).kind.UnwindTerminate[1].id=999;}],
    ['append','retire',flow,(_,s)=>{s[7].StorageDead=4;}],
    ['append','return',flow,(_,s)=>{s[10].Assign[1].Use[0].Move.kind.Local=0;}],
    ['append','push',call,(_,s)=>{s[6].Call.call.func.Regular.kind.Fun=999;}],
    ['append','allocator','Vec::push call instantiation mismatch',(_,s)=>{s[6].Call.call.func.Regular.generics.types[1].Untagged.Adt.id=999;}],
    ['append','value',call,(_,s)=>{s[6].Call.call.args[1].Move.kind.Local=2;}],
    ['append','cleanup',cleanup,(_,s)=>{s[6].Call.on_unwind.statements.pop();}],
    ['append','glue','unknown conditional Vec drop glue',(_,s)=>{s[11].Drop.fn_ptr.kind.Fun=999;}],
    ['extend','mutability',receiver,d=>{d.signature.inputs[0].Untagged.Ref[2]='Shared';}],
    ['extend','region',receiver,d=>{d.body.Structured.locals.locals[1].ty.Untagged.Ref[0].Body=3;}],
    ['extend','binder',receiver,d=>{d.generics.regions[0].late_bound=false;}],
    ['extend','projection',flow,(_,s)=>{s[2].Assign[1].Ref.place.kind.Projection[0].kind.Local=0;}],
    ['extend','resume',cleanup,(_,s)=>{s[5].Call.on_unwind.statements.at(-1).kind='Return';}],
  ]) {
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    change(decl,decl.body.Structured.body.statements.map(step=>step.kind));
    const id=width+'-bad-'+name+'-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-'+name+'.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveWordVectors.lean'));
const step='bindStep (invoke receiver value) fun _ t => (.ok result, t)';
assert.equal(model.split(step).length,2);
const changed=save(file('Stale.lean'),model.replace(step,
  'fun s => bindStep (invoke receiver value) (fun _ _ => (.ok result, s)) s'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'stale push state');
save(file('Stale.log'),log);
const failures=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.deepEqual(failures.map(e=>{
  assert.equal(e[2],'unsolved goals');
  const prefix=model.split('\n').slice(0,Number(e[1])).join('\n');
  return [...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
}),['owned','borrowed']);
assert.equal(log.match(/⊢ s = t/g)?.length,2);
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,52);
assert.equal(report.native,480);
save(file('report.json'),report);
console.log('Live word vectors', report.native,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception cuts,',report.refused.length,'refusals');
