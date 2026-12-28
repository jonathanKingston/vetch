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
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
assert.equal(hash(app),load(join(build,'package/package.json')).reviewed);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/bool_vectors.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,62);
const report={oracle:hash(old),candidate:hash(app),source:hash(source),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const names=['bit','put','choose','pack','shift','moved','word'];
const invalid={name:'TypeError',message:'Invalid Rust value'};
const panic={name:'Error',message:'Rust panic'};

function native(api) {
  function compare(run,value) {
    if(value===null) assert.throws(run,panic);
    else assert.equal(run(),value);
  }
  for(const [v,x,out,first,rest,reads] of rows) {
    const a=[...v];
    compare(()=>api.bit(a),first);
    for(const [i,n] of [0,1,3,0xffffffff].entries()) compare(()=>api.choose(a,n),reads[i]);
    assert.equal(api.moved(a),a);
    assert.deepEqual(a,v);
    compare(()=>api.shift(a),first);
    assert.deepEqual(a,rest);
    const b=[...v],c=[...v];
    assert.equal(api.put(b,x),undefined);
    assert.deepEqual(b,out);
    assert.equal(api.pack(c,x),c);
    assert.deepEqual(c,out);
  }
  assert.equal(api.word([7]),7);
  assert.throws(()=>api.word([true]),invalid);
  for(const bad of [null,{},0,1,undefined,'',new Boolean(false),1n]) {
    for(const name of names.slice(0,-1)) assert.throws(()=>api[name]([bad],true),invalid);
    const a=[false];
    assert.throws(()=>api.put(a,bad),{name:'TypeError',message:'Expected a Rust bool'});
    assert.deepEqual(a,[false]);
  }
  assert.throws(()=>api.choose([true],false),{name:'RangeError',message:'Expected a Rust u32'});
  assert.throws(()=>api.shift(Object.freeze([false])),TypeError);
  // A nested invocation must not replace the receiver held by the outer call.
  const inner=[],outer=[false];
  outer.push=function(x){assert.equal(this,outer);api.put(inner,!x);this[0]=x;};
  assert.equal(api.pack(outer,true),outer);
  assert.deepEqual(inner,[false]);
  assert.equal(outer[0],true);
}
function trace(api,name,mode,cut) {
  const events=[],data=[false,true],token={};
  function note(...event){events.push(event);if(events.length===cut) throw token;}
  let n=0;
  const receiver=new Proxy(data,{
    get(target,key,self) {
      note('get',key);
      if(key==='length'&&++n===4&&mode==='shrink') return 0;
      if(key==='0'&&mode==='change') return target[0]=!target[0];
      if(key==='push'&&mode==='custom') return function(x){
        assert.equal(this,receiver);
        target.push(x);
        note('pushed',x);
      };
      if(key==='splice'&&mode==='custom') return function(i,count){
        assert.equal(this,receiver);
        const [x]=target.splice(i,count);
        note('removed',x);
        return {get 0(){note('read');return x;}};
      };
      return Reflect.get(target,key,self);
    },
    set(target,key,x) {note('set',key,x);return Reflect.set(target,key,x);},
    deleteProperty(target,key) {note('delete',key);return Reflect.deleteProperty(target,key);},
    has(target,key) {note('has',key);return Reflect.has(target,key);},
  });
  let result;
  try {
    result=api[name](receiver,name==='choose'?0:true);
    if(result===receiver) result='identity';
  } catch(e) {
    if(e===token) result='injected';
    else {assert.equal(e.message,'Rust panic');assert.equal(e.name,'Error');result='bounds';}
  }
  if(cut!==undefined) assert.equal(result,'injected');
  return {events,result,data};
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
    emit(direct,input,config,path('direct'));
    matchPair(path('shared'),path('direct'));
    if(selection==='all') {
      native(left);native(right);
      report.native+=rows.length*10;
      for(const name of names.slice(0,-1)) for(const mode of ['custom','change','shrink']) {
        const expected=trace(left,name,mode);
        assert.deepEqual(trace(right,name,mode),expected);
        report.histories++;
        for(let i=1;i<=expected.events.length;i++) {
          assert.deepEqual(trace(right,name,mode,i),trace(left,name,mode,i));
          report.cuts++;
        }
      }
      const late=()=>{let n=0;return new Proxy([true],{get:(a,k)=>k==='0'&&++n===2?1:a[k]});};
      assert.equal(left.bit(late()),1);
      assert.throws(()=>right.bit(late()),invalid);
    }
    report.pairs[id]={input:digest,legacy,shared};
  }
  const flow='word vector move, borrow or result mismatch';
  const receiver='expected a closed word vector receiver';
  const cleanup='word vector release or unwind mismatch';
  const call='word vector call or instantiation mismatch';
  const u32={Untagged:{Scalar:{Integer:{Unsigned:'U32'}}}};
  const bool={Untagged:{Scalar:'Bool'}};
  for(const [name,label,reason,change] of [
    ['bit','item',call,(_,s)=>{s[4].Call.call.func.Regular.generics.types[0]=u32;}],
    ['bit','result',call,(_,s)=>{s[4].Call.call.func.Regular.generics.types[3]=u32;}],
    ['bit','copy',flow,(_,s,get)=>{s[5].Assign[1].Use[0].Copy[1]=get('word')[5].Assign[1].Use[0].Copy[1];}],
    ['bit','drop',cleanup,(_,s)=>{s[8].Drop.place.kind.Local=2;}],
    ['choose','int',receiver,d=>{d.signature.inputs[1]=bool;}],
    ['choose','bind',receiver,d=>{d.generics.regions[0].late_bound=false;}],
    ['choose','indexcopy',flow,(_,s,get)=>{s[6].Assign[1].Use[0].Copy[1]=get('bit')[5].Assign[1].Use[0].Copy[1];}],
    ['put','value',receiver,d=>{d.signature.inputs[1]=u32;}],
    ['put','loan',flow,(_,s)=>{s[2].Assign[1].Ref.kind='Shared';}],
    ['put','impl','Vec::push call instantiation mismatch',(_,s)=>{s[5].Call.call.func.Regular.generics.types[0]=u32;}],
    ['put','unwind',cleanup,(_,s)=>{s[5].Call.on_unwind.statements.at(-1).kind='Return';}],
    ['pack','move',flow,(_,s)=>{s[10].Assign[1].Use[0].Move.kind.Local=0;}],
    ['shift','method',call,(_,s)=>{s[3].Call.call.func.Regular.generics.types[0]=u32;}],
    ['word','bool',flow,(_,s,get)=>{s[5].Assign[1].Use[0].Copy[1]=get('bit')[5].Assign[1].Use[0].Copy[1];}],
  ]) {
    const doc=load(input);
    const find=n=>llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===n);
    const get=n=>find(n).body.Structured.body.statements.map(step=>step.kind);
    change(find(name),get(name),get);
    const id=width+'-bad-'+name+'-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-'+name+'.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveWordVectors.lean'));
const step='| .boolean b => some b';
assert.equal(model.split(step).length,2);
const changed=save(file('Inverted.lean'),model.replace(step,'| .boolean b => some (!b)'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'flipped Boolean');
save(file('Inverted.log'),log);
const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert(errors[0][2].startsWith('Tactic `rfl` failed'));
assert(log.includes('⊢ boolElement (Observed.boolean b) = some b'));
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'bool_roundtrip');
assert.equal(Object.keys(report.pairs).length,16);
assert.equal(report.refused.length,28);
assert.equal(report.native,1240);
save(file('report.json'),report);
console.log('Boolean vectors',report.native,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception cuts,',report.refused.length,'refusals');
