// Original compiler, native Rust, and the opt-in floating Result.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
mkdirSync(out);
const file=n=>join(out,n),bin=n=>join(build,'package/llbc-emit-js-'+n);
const old=join(work,'target-reference/debug/llbc-emit-js');
const direct=bin('standalone'),app=bin('reviewed');
const info=load(join(build,'package/package.json'));
assert.equal(hash(direct),info.standalone);
assert.equal(hash(app),info.reviewed);
const source='tools/cli_equivalence/float_results.rs';
const flags=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...flags,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
// Uint64 bit strings preserve all native inputs, including both zeros.
// Only NaN classification is public in JavaScript.
const number=hex=>Buffer.from(hex,'hex').readDoubleBE(0);
const rows=success(run(file('native'),[]),'native run').trim().split('\n').map(line=>{
  const fields=line.trim().split(' ');
  assert.equal(fields.length,6);
  return fields.map(number);
});
assert.equal(rows.length,64);
const names=['select','recover'];
const contracts=new Contracts(out);
const report={source:hash(source),reference:hash(old),package:hash(app),pairs:{},native:0,
  invalid:0,strict:0,histories:0,cuts:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function trace(fn,key,cut=0){
  const token={},log=[];
  const step=k=>{log.push(k);if(log.length===cut)throw token;};
  let reads=0;
  const arg=new Proxy({[key]:0},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){step('own '+k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read '+k);
      assert.equal(k,key);
      if(++reads===1)return NaN;
      assert.equal(reads,2);
      assert.equal(fn({[key]:Infinity},0),Infinity);
      step('reentered');
      return -0;
    },
  });
  try{
    assert.equal(fn(arg,13),-0);
    assert.equal(cut,0);
    assert.equal(reads,2);
    return log;
  }catch(e){
    assert(cut);
    assert.equal(e,token);
    return log;
  }
}
function check(name,before,after){
  const left=name==='select',key=left?'ok':'err';
  for(const [x,y,ok1,err1,ok2,err2] of rows){
    for(const fn of [before,after]){
      assert.equal(fn(Object.freeze({ok:left?x:7}),y),left?ok1:ok2);
      assert.equal(fn(Object.freeze({err:left?7:x}),y),left?err1:err2);
    }
    report.native+=2;
  }
  for(const bad of ['0',null,1n,false,{},undefined]){
    for(const fn of [before,after]){
      assert.throws(()=>fn({[key]:bad},0),invalid);
      assert.throws(()=>fn({[key]:1},bad),{name:'TypeError',message:'Expected a Rust f64'});
      const fault={};
      assert.throws(()=>fn({get [key](){throw fault;}},bad),e=>e===fault);
    }
    report.invalid+=2;
  }
  const late=()=>{let n=0;return {get [key](){return ++n===1?-0:'late';}};};
  assert.equal(before(late(),1),'late');
  assert.throws(()=>after(late(),1),invalid);
  report.strict++;
  const history=trace(before,key);
  assert.deepEqual(trace(after,key),history);
  report.histories++;
  for(let i=1;i<=history.length;i++){
    const prefix=trace(before,key,i);
    assert.deepEqual(prefix,history.slice(0,i));
    assert.deepEqual(trace(after,key,i),prefix);
    report.cuts++;
  }
}

for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...flags,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse',...names]) {
    const selected=selection==='all'?names:selection==='reverse'?[...names].reverse():[selection];
    const prefix=width+'-'+selection,path=side=>file(prefix+'-'+side+'.mjs');
    const spec=save(file(prefix+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    for(const [side,bin] of [['old',old],['direct',direct],['reviewed',app],['repeat',app]]) {
      absent(pair(path(side)));
      const p=run(bin,[input,path(side),spec],{PATH:''});
      assert.equal(success(p,prefix+' '+side),'');
      assert.equal(p.stderr,'');
    }
    matchPair(path('reviewed'),path('repeat'));
    matchPair(path('reviewed'),path('direct'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('reviewed'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const before=await moduleAt(path('old')),after=await moduleAt(path('reviewed'));
    assert.deepEqual(Object.keys(after).sort(),[...selected].sort());
    for(const name of selected) check(name,before[name],after[name]);
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  const config=file(width+'-select.json');
  for(const [label,compiler,spec,error] of [
    ['plain',direct,{export_only:['select']},'payload function 20: unsupported payload type'],
    ['strict',bin('shared'),load(config),'Result payload is outside the checked value types'],
  ]){
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(compiler,[input,js,save(file(id+'.json'),spec)],{PATH:''}),id,'LLBC emission failed: '+error,pair(js));
    report.refused.push(id);
  }
  const tag='Result input 20: wrong, duplicate or mistyped payload discriminant';
  for(const [label,expected,edit] of [
    ['local','invalid standard Result declaration',(r)=>{r.item_meta.is_local=true;}],
    ['tag',tag,(_,s)=>{s[1].Switch.data.branches[1][0].Untagged.kind.Discriminant[1]=0;}],
    ['nominal',tag,(_,s)=>{s[1].Switch.data.branches[1][0].Untagged.kind.Discriminant[0].id=999;}],
    ['copy','Result input 20: payload Copy witness mismatch',(_,s)=>{s[3].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['wrong-arm','Result input 20: Result projection outside selected arm',(_,s)=>{s[3].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[0]=1;}],
  ]){
    const doc=load(input),t=doc.translated,f=t.fun_decls[20].Ok;
    edit(t.type_decls[f.signature.inputs[0].Untagged.Adt.id].Ok,f.body.Structured.body.statements.map(s=>s.kind));
    assert.notDeepEqual(doc,load(input));
    const id=width+'-bad-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+expected,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.native,1536);
assert.equal(report.invalid,144);
assert.equal(report.histories,12);
assert.equal(report.cuts,90);
assert.equal(report.strict,12);
assert.equal(report.refused.length,14);
const model=read(join(root,'proof/LiveResultInputs.lean'));
const claim='(.ok 0x8000000000000000, 3) := by rfl';
assert.equal(model.split(claim).length,2);
const wrong=save(file('LostSign.lean'),model.replace(claim,'(.ok 0, 3) := by rfl'));
const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const log=requireKernelFalseClaim(result,'lost sign of zero');
save(file('LostSign.log'),log);
const errors=[...log.matchAll(/LostSign\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'float_negative_zero');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Floating Result',report.native,'native comparisons,',report.histories,'histories,',
  report.cuts,'exception cuts,',report.invalid,'invalid calls,',report.strict,'strict late reads and',report.refused.length,'refusals');
