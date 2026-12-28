// Read a numeric product through the live guard, then read its fields again in source order.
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
const source='tools/cli_equivalence/numeric_products.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,45);
const bits=new DataView(new ArrayBuffer(8));
function f64(raw) {
  bits.setBigUint64(0,BigInt(raw));
  return bits.getFloat64(0);
}
const names=['read','floating','point','difference','double'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,panics:0,histories:0,cuts:0,late:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function compare(name,a,b) {
  for(const [x,y,signed,float,difference,point,doubled] of rows) {
    const input=Object.freeze({x:f64(x),y,extra:true});
    const expected={read:signed,floating:f64(float),difference:f64(difference),point:f64(point),double:doubled[0]}[name];
    if(expected===undefined) {
      assert.equal(name,'double');
      for(const fn of [a,b])assert.throws(()=>fn(input),{name:'Error',message:'Rust panic'});
      report.panics++;
    } else {
      for(const fn of [a,b])assert(Object.is(fn(input),expected),name+' '+x+' '+y);
    }
    report.observations++;
  }
  const rejected=[null,[],{},Object.create({x:0,y:2}),{x:'0',y:1},{x:null,y:1},
    ...[-0,2147483648,-2147483649,0.25,NaN,Infinity,-Infinity,'7',false,{},1n].map(y=>({x:0,y}))];
  for(const value of rejected) {
    for(const fn of [a,b])assert.throws(()=>fn(value),invalid);
    report.invalid++;
  }
}
function replay(fn,cut=0) {
  const fault={},trace=[];
  let xf=0,yi=0;
  function step(s) {
    trace.push(s);
    if(trace.length===cut)throw fault;
  }
  const arg=new Proxy({x:1,y:1},{
    getOwnPropertyDescriptor(obj,k) {step('has '+k);return Reflect.getOwnPropertyDescriptor(obj,k);},
    get(_,k) {
      step('get '+k);
      if(k==='x')return ++xf===1?17.5:-0.5;
      assert.equal(k,'y');
      return [3,-2,77,44,-8,6][yi++];
    }
  });
  let result;
  try {result=fn(arg);} catch(e) {
    assert.equal(e,fault);
    return {trace,threw:true};
  }
  assert.equal(cut,0);
  return {trace,result};
}
function histories(name,a,b) {
  const expected=replay(a);
  const order={read:'y',floating:'x',point:'xy',difference:'yx',double:'yy'}[name];
  assert.deepEqual(expected.trace,['has x','get x','has y',...Array(4).fill('get y'),...[...order].map(k=>'get '+k)]);
  assert.deepEqual(replay(b),expected);
  report.histories++;
  for(let cut=1;cut<=expected.trace.length;cut++) {
    const prior=replay(a,cut);
    assert(prior.threw);
    assert.deepEqual(replay(b,cut),prior);
    report.cuts++;
  }
  // At the body read, the legacy emitter can consume a value outside
  // the declared type. Keep the stricter check and record the difference.
  if(name==='read') {
    function changing(){let i=0;return {x:0,get y(){return ++i<=4?1:-0;}};}
    assert(Object.is(a(changing()),-0));
    assert.throws(()=>b(changing()),invalid);
    report.late++;
  }
}
const mutations=[
  ['signed-witness',(_,s)=>{s[5].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
  ['float-witness',(_,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
  ['wrong-field',(_,s)=>{s[5].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=0;}],
  ['float-width',(_,s)=>{s[2].Assign[1].Use[0].Copy[0].ty.Untagged.Scalar.Float='F32';}],
  ['cast-width',(_,s)=>{s[6].Assign[1].UnaryOp[0].Cast.Scalar.Float='F32';}],
  ['cast-input',(_,s)=>{s[6].Assign[1].UnaryOp[1].Move.kind.Local=2;}],
  ['result',(_,s)=>{s[8].Assign[0].ty.Untagged.Scalar.Float='F32';}],
  ['overflow',(_,s)=>{s[8].Assign[1].BinaryOp[0].Add='Panic';}],
  ['moved',(_,s)=>{s[8].Assign[1].BinaryOp[2].Move.kind.Local=2;}],
  ['unsigned-field',d=>{d.body.Structured.locals.locals[4].ty.Untagged.Scalar.Integer={Unsigned:'U32'};}],
];
const failures={
  'signed-witness':'payload Copy witness mismatch','float-witness':'payload Copy witness mismatch',
  'wrong-field':'mismatched payload place type','float-width':'copy of non-Copy payload',
  'cast-width':'unsupported payload type','cast-input':'payload local annotation mismatch',
  result:'payload local annotation mismatch',overflow:'unsupported numeric product operation',
  moved:'use after payload move','unsigned-field':'payload local annotation mismatch',
};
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
  for(const [tag,edit] of mutations) {
    const doc=load(input),d=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='point');
    const s=d.body.Structured.body.statements.map(t=>t.kind);
    const start=JSON.stringify(doc);
    edit(d,s);
    assert.notEqual(JSON.stringify(doc),start,tag);
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    const p=run(app,[save(file(id+'.llbc'),doc),js,file(width+'-all.json')],{PATH:''});
    refusal(p,id,'LLBC emission failed: payload function '+d.def_id+': '+failures[tag],pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,12);
assert.equal(report.observations,900);
assert.equal(report.panics,72);
assert.equal(report.invalid,340);
assert.equal(report.histories,10);
assert.equal(report.cuts,86);
assert.equal(report.late,2);
assert.equal(report.refused.length,20);
const model=read(join(root,'proof/LlbcLivePayloads.lean'));
const test='signedGuard nextRadius () valid valid valid valid nextRadius 0';
assert.equal(model.split(test).length,2);
const swapped=save(file('Skipped.lean'),model.replace(test,'triple nextRadius () valid valid valid nextRadius 0'));
const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,swapped]);
const log=requireKernelFalseClaim(result,'skipped signed observation');
save(file('Skipped.log'),log);
const errors=[...log.matchAll(/Skipped\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.deepEqual(errors.map(e=>{
  assert.match(e[2],/Tactic .rfl. failed/);
  const prefix=model.split('\n').slice(0,Number(e[1])).join('\n');
  return [...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
}),['signed_count']);
save(file('report.json'),report);
console.log('Numeric products',report.observations,'native and panic comparisons,',report.invalid,'invalid inputs,',
  report.cuts,'injected exceptions,',report.refused.length,'LLBC refusals and skipped guard rejected');
