// Compare immutable Charon inputs through both packaged modes and the
// separately built original emitter. Do not normalize observable numbers.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireLeanRejection} from '../lean_rejection.mjs';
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
const source='tools/cli_equivalence/numeric_vectors.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const native=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(native.length,13);
const prefixes=['signed','real'];
const operations=['read','first','put','take','pack','pass'];
const names=prefixes.flatMap(p=>operations.map(op=>p+'_'+op));
const invalid={name:'TypeError',message:'Invalid Rust value'};
const bounds={name:'Error',message:'Rust panic'};
const report={oracle:hash(oracle),candidate:hash(app),source:hash(source),pairs:{},native:0,cuts:0,histories:0,refused:[]};
const fromBits=hex=>Buffer.from(hex,'hex').readDoubleBE();

function checkNative(api) {
  for(const [p,,raw,read,first,taken,list] of native) {
    const decode=p==='real'?fromBits:x=>x;
    const x=decode(raw), v=[p==='real'?-0:17,x];
    assert.equal(api[p+'_read'](v,1),decode(read));
    assert.equal(api[p+'_first'](v),decode(first));
    assert.equal(api[p+'_put'](v,x),undefined);
    assert.equal(api[p+'_take'](v),decode(taken));
    assert.equal(api[p+'_pass'](v),v);
    assert.equal(api[p+'_pack'](v,x),v);
    assert.deepEqual(v,list.map(decode));
  }
}

function checkBoundary(api,p) {
  const read=api[p+'_read'],put=api[p+'_put'],take=api[p+'_take'];
  for(const x of [null,true,'0',1n,undefined,{valueOf(){assert.fail('coercion');}},
    ...(p==='signed'?[-0,1.5,2**31,-(2**31)-1,NaN,Infinity,-Infinity]:[])]) {
    assert.throws(()=>read([x],0),invalid);
    const values=[4];
    assert.throws(()=>put(values,x),p==='signed'
      ? {name:'RangeError',message:'Expected a Rust i32'}
      : {name:'TypeError',message:'Expected a Rust f64'});
    assert.deepEqual(values,[4]);
  }
  assert.throws(()=>read([],0),bounds);
  assert.throws(()=>read([1],0xffffffff),bounds);
  for(const i of [-1,0.5,2**32]) assert.throws(()=>read([1],i),{name:'RangeError',message:'Expected a Rust u32'});
  assert.throws(()=>take([]),bounds);
}

function history(api,p,op,mode,cut) {
  const events=[],fault={},values=[-3,4];
  function note(...event) {events.push(event);if(cut===events.length) throw fault;}
  let lengths=0,reads=0;
  const value=p==='real'?-0:-2147483648;
  const receiver=new Proxy(values,{
    get(t,key,receiver) {
      note('get',String(key));
      if(key==='length'&&++lengths===4&&mode==='shrink') return 0;
      if(key==='0'&&++reads===2&&mode==='change') {
        note('nested',api[p+'_read']([value],0));
        return value;
      }
      return Reflect.get(t,key,receiver);
    },
    set(t,k,v){note('set',String(k),v);return Reflect.set(t,k,v);},
    deleteProperty(t,k){note('delete',String(k));return Reflect.deleteProperty(t,k);},
    has(t,k){note('has',String(k));return Reflect.has(t,k);},
  });
  let result;
  try {
    result=api[p+'_'+op](receiver,op==='read'?0:value);
    if(result===receiver)result='identity';
  } catch(e) {
    if(e===fault) result='injected';
    else {assert.equal(e.message,'Rust panic');assert.equal(e.name,'Error');result='bounds';}
  }
  if(cut) assert.equal(result,'injected');
  return {events,result,values};
}

function checkLive(a,b) {
  for(const p of prefixes) {
    checkBoundary(a,p);
    checkBoundary(b,p);
    for(const op of operations) for(const mode of ['ordinary','change','shrink']) {
      const expected=history(a,p,op,mode);
      assert.deepEqual(history(b,p,op,mode),expected);
      report.histories++;
      for(let i=1;i<=expected.events.length;i++) {
        assert.deepEqual(history(b,p,op,mode,i),history(a,p,op,mode,i));
        report.cuts++;
      }
    }
    // Keep stricter post-guard behavior explicit. A splice has committed
    // before the invalid value is detected. Never roll that write back.
    for(const api of [a,b]) {
      const values=[1,2];
      let n=0;
      const late=new Proxy(values,{get:(t,k,r)=>k==='0'&&++n===2?false:Reflect.get(t,k,r)});
      if(api===a) assert.equal(api[p+'_take'](late),false);
      else assert.throws(()=>api[p+'_take'](late),invalid);
      assert.deepEqual(values,[2]);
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
      report.native+=6*native.length;
      checkLive(a,b);
    }
    report.pairs[id]={input:digest,legacy,shared};
  }
  const flow='word vector move, borrow or result mismatch';
  const receiver='expected a closed word vector receiver';
  const cleanup='word vector release or unwind mismatch';
  const call='word vector call or instantiation mismatch';
  const i32={Untagged:{Scalar:{Integer:{Signed:'I32'}}}};
  const f64={Untagged:{Scalar:{Float:'F64'}}};
  for(const [name,label,reason,change] of [
    ['signed_first','item',call,(_,s)=>{s[4].Call.call.func.Regular.generics.types[0]=f64;}],
    ['real_first','copy',flow,(_,s,get)=>{s[5].Assign[1].Use[0].Copy[1]=get('signed_first')[5].Assign[1].Use[0].Copy[1];}],
    ['signed_first','drop',cleanup,(_,s)=>{s[8].Drop.place.kind.Local=2;}],
    ['real_read','bind',receiver,d=>{d.generics.regions[0].late_bound=false;}],
    ['signed_read','indexcopy',flow,(_,s,get)=>{s[6].Assign[1].Use[0].Copy[1]=get('real_first')[5].Assign[1].Use[0].Copy[1];}],
    ['real_read','index',receiver,d=>{d.signature.inputs[1]=i32;}],
    ['signed_put','value',receiver,d=>{d.signature.inputs[1]=f64;}],
    ['real_put','loan',flow,(_,s)=>{s[2].Assign[1].Ref.kind='Shared';}],
    ['real_put','impl','Vec::push call instantiation mismatch',(_,s)=>{s[5].Call.call.func.Regular.generics.types[0]=i32;}],
    ['signed_put','unwind',cleanup,(_,s)=>{s[5].Call.on_unwind.statements.at(-1).kind='Return';}],
    ['signed_pack','move',flow,(_,s)=>{s[10].Assign[1].Use[0].Move.kind.Local=0;}],
    ['real_take','method',call,(_,s)=>{s[3].Call.call.func.Regular.generics.types[0]=i32;}],
  ]) {
    const doc=load(input);
    const find=n=>llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===n);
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
const step='| .negZero => none';
assert.equal(model.split(step).length,2);
const changed=save(file('Zero.lean'),model.replace(step,'| .negZero => some 0'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'signed negative zero');
save(file('Zero.log'),log);
const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert(errors[0][2].startsWith('Tactic `rfl` failed'));
assert(log.includes('⊢ signedElement Numeric.negZero = none'));
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'signed_negative_zero');
assert.equal(Object.keys(report.pairs).length,26);
assert.equal(report.refused.length,24);
assert.equal(report.histories,72);
assert.equal(report.cuts,600);
save(file('report.json'),report);
console.log('Numeric vectors',report.native,'native comparisons',report.histories,'histories',report.cuts,'exception cuts',report.refused.length,'refusals');
