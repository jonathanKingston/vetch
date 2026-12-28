// Mutate a checked numeric field and observe effects after the setter.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(s=>resolve(s));
mkdirSync(out);
const file=n=>join(out,n);
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
const packageInfo=load(join(build,'package/package.json'));
assert.equal(hash(app),packageInfo.reviewed);
assert.equal(hash(direct),packageInfo.standalone);
const contracts=new Contracts(out);
const source='tools/cli_equivalence/numeric_fields.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,240);
const strict=join(build,'package/llbc-emit-js-shared');
const bits=new DataView(new ArrayBuffer(8));
function f64(raw) {
  bits.setBigUint64(0,BigInt(raw));
  return bits.getFloat64(0);
}
const names=['set','store_read','move_x','replace'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,late:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};
const signed=name=>name==='set'||name==='store_read';
function compare(name,a,b) {
  for(const [value,set,stored,initial,delta,result,total,replaced] of rows) {
    const arg=signed(name)?value:f64(delta);
    const x=signed(name)?0:f64(initial);
    const after={set,store_read:stored,move_x:f64(total),replace:f64(replaced)}[name];
    const ret={store_read:stored,move_x:f64(result)}[name];
    for(const fn of [a,b]){
      const input={x,more:4};
      assert(Object.is(fn(input,arg),ret));
      assert(Object.is(input.x,after));
      assert.equal(input.more,4);
    }
    report.observations++;
  }
  for(const x of [null,undefined,'',false,1n,{},...(signed(name)?[-0,NaN,Infinity,2**31,-2147483649,0.5]:[])]) {
    for(const fn of [a,b]){
      assert.throws(()=>fn({x},1),invalid);
      const record={x:1};
      assert.throws(()=>fn(record,x),signed(name)?{name:'RangeError',message:'Expected a Rust i32'}:
        {name:'TypeError',message:'Expected a Rust f64'});
      assert.equal(record.x,1);
      assert.throws(()=>fn({x},x),invalid);
    }
    report.invalid+=3;
  }
}
function replay(fn,cut=0) {
  const fault={},trace=[];
  let gets=0,stored;
  function step(...site) {
    trace.push(site);
    if(trace.length===cut)throw fault;
  }
  const input=new Proxy({x:1},{
    getOwnPropertyDescriptor(t,k) {step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k) {
      step('get',k);
      return stored===undefined?++gets:stored*2;
    },
    set(t,k,v) {
      stored=v;
      step('set',k,v);
      return true;
    }
  });
  let result;
  try {result=fn(input,7);} catch(e) {
    assert.equal(e,fault);
    return {trace,stored,threw:true};
  }
  assert.equal(cut,0);
  return {trace,stored,result};
}
function histories(name,a,b) {
  const expected=replay(a);
  const reads=signed(name)?4:name==='move_x'?2:1;
  const value=name==='move_x'?9:7,readback=name==='store_read'||name==='move_x';
  assert.deepEqual(expected,{stored:value,result:readback?value*2:undefined,trace:[
    ['own','x'],...Array(reads).fill(['get','x']),['set','x',value],...(readback?[['get','x']]:[])]});
  assert.deepEqual(replay(b),expected);
  report.histories++;
  for(let cut=1;cut<=expected.trace.length;cut++) {
    const prior=replay(a,cut);
    assert(prior.threw);
    assert.deepEqual(replay(b,cut),prior);
    report.cuts++;
  }
  if(readback){
    function changed(){
      let written=false;
      return {get x(){return written?null:1;},set x(_){written=true;}};
    }
    assert.equal(a(changed(),2),null);
    assert.throws(()=>b(changed(),2),invalid);
    report.late++;
  }
}
const bad='expected a closed scalar field update';
const slot='invalid word update storage or value';
const operand='invalid word update operand or Copy evidence';
const mutations=[
 ['set','binder',bad,d=>{d.generics.regions[0].late_bound=false;}],
 ['set','slot',slot,(_,s)=>{s[3].Assign[0].kind.Projection[1].Field[1]=3;}],
 ['set','signed-copy',operand,(_,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
 ['set','move',slot,(_,s)=>{s[3].Assign[1].Use[0].Move.kind.Local=0;}],
 ['move_x','receiver',slot,(_,s)=>{s[3].Assign[0].kind.Projection[0].kind.Projection[0].kind.Local=2;}],
 ['move_x','float-copy',operand,(_,s)=>{s[3].Assign[1].BinaryOp[1].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
 ['move_x','add-mode',operand,(_,s)=>{s[3].Assign[1].BinaryOp[0].Add='Panic';}],
 ['move_x','return-copy',operand,(_,s)=>{s[5].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
 ['move_x','stale',slot,(_,s)=>{s[5].Assign[1].Use[0].Copy[0]=s[2].Assign[0];}],
 ['move_x','duplicate-id',bad,d=>{const s=d.body.Structured.body.statements;s[3].id=s[2].id;}],
 ['store_read','region',bad,d=>{d.body.Structured.bound_body_regions=4;}],
 ['store_read','post-return',slot,(_,s)=>{s[6].StorageDead=3;}],
];
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const selected=selection==='all'?names:[selection];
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
    for(const name of selected) {
      compare(name,before[name],after[name]);
      if(selection==='all')histories(name,before[name],after[name]);
    }
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  function deny(tag,bin,path,spec,reason) {
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    const p=run(bin,[path,js,spec],{PATH:''});
    refusal(p,id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  const spec=file(width+'-all.json');
  const blocked='storage plan requires u32/bool/unit or flat records';
  deny('strict',strict,input,spec,blocked);
  deny('bare',app,input,save(file(width+'-bare.json'),{}),blocked);
  for(const [name,tag,reason,edit] of mutations) {
    const doc=load(input),d=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const s=d.body.Structured.body.statements.map(t=>t.kind);
    const start=JSON.stringify(doc);
    edit(d,s);
    assert.notEqual(JSON.stringify(doc),start,tag);
    deny(tag,app,save(file(width+'-'+tag+'.llbc'),doc),spec,reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.observations,3840);
assert.equal(report.invalid,432);
assert.equal(report.histories,8);
assert.equal(report.cuts,42);
assert.equal(report.late,4);
assert.equal(report.refused.length,28);
const model=read(join(root,'proof/LiveScalarFields.lean'));
const result='3 = (8, .ok 8)';
assert.equal(model.split(result).length,2);
const stale=save(file('Stale.lean'),model.replace(result,'3 = (8, .ok 4)'));
const check=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,stale]);
const log=requireKernelFalseClaim(check,'returning the pre-setter value');
save(file('Stale.log'),log);
const errors=[...log.matchAll(/Stale\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'transformed_setter');
save(file('report.json'),report);
console.log('Numeric updates',report.observations,'native comparisons,',report.invalid,'invalid inputs,',
  report.cuts,'injected exceptions,',report.refused.length,'refusals and stale result rejected');
