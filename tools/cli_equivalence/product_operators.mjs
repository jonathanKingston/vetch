// Check signed literals and Boolean negation after live product reads.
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
const source='tools/cli_equivalence/product_operators.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native run').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,28);
const names=['scale','reverse','increment','invert'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,panics:0,histories:0,cuts:0,late:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};
function compare(name,a,b) {
  for(const [x,flag,scale,reverse,increment,invert] of rows) {
    const input=Object.freeze({x,flag,extra:17});
    const expected={scale:scale[0],reverse:reverse[0],increment:increment[0],invert}[name];
    if(expected===undefined) {
      for(const fn of [a,b])assert.throws(()=>fn(input),{name:'Error',message:'Rust panic'});
      report.panics++;
    } else {
      for(const fn of [a,b])assert(Object.is(fn(input),expected),name+' '+x+' '+flag);
    }
    report.observations++;
  }
  const rejected=[null,[],{},Object.create({x:1,flag:true}),{x:1,flag:1},{x:1},{flag:true},
    ...[-0,2147483648,-2147483649,0.25,NaN,Infinity,-Infinity,'7',false,{},1n].map(x=>({x,flag:true}))];
  for(const value of rejected) {
    for(const fn of [a,b])assert.throws(()=>fn(value),invalid);
    report.invalid++;
  }
}
function replay(fn,cut=0) {
  const fault={},trace=[];
  let xi=0,bi=0;
  function step(s) {
    trace.push(s);
    if(trace.length===cut)throw fault;
  }
  const arg=new Proxy({x:1,flag:true},{
    getOwnPropertyDescriptor(obj,k) {step('has '+k);return Reflect.getOwnPropertyDescriptor(obj,k);},
    get(_,k) {
      step('get '+k);
      if(k==='x')return [3,-2,77,44,-8][xi++];
      assert.equal(k,'flag');
      return ++bi===1;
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
  assert.deepEqual(expected.trace,['has x',...Array(4).fill('get x'),'has flag','get flag',
    name==='invert'?'get flag':'get x']);
  assert.equal(expected.result,{scale:-16,reverse:24,increment:-7,invert:true}[name]);
  assert.deepEqual(replay(b),expected);
  report.histories++;
  for(let cut=1;cut<=expected.trace.length;cut++) {
    const prior=replay(a,cut);
    assert(prior.threw);
    assert.deepEqual(replay(b,cut),prior);
    report.cuts++;
  }
  // Record out-of-contract late reads separately. Validation must not be weakened.
  if(name==='invert') {
    function changing(){let i=0;return {x:0,get flag(){return ++i===1?true:0;}};}
    assert.equal(a(changing()),true);
    assert.throws(()=>b(changing()),invalid);
    report.late++;
  }
}
const literal=s=>s[4].Assign[1].BinaryOp[2].Const.Untagged;
const mutations=[
  ['scale','leading',s=>{literal(s).kind.Integer.Signed[1]='02';},'mistyped or noncanonical i32 literal'],
  ['scale','range',s=>{literal(s).kind.Integer.Signed[1]='2147483648';},'invalid i32 literal'],
  ['scale','width',s=>{literal(s).kind.Integer.Signed[0]='I64';},'mistyped or noncanonical i32 literal'],
  ['scale','annotation',s=>{literal(s).ty.Untagged.Scalar.Integer.Signed='I64';},'scalar Core supports only u8/u32/usize/bool/unit'],
  ['scale','bool-type',s=>{literal(s).ty.Untagged.Scalar='Bool';},'mistyped or noncanonical i32 literal'],
  ['scale','overflow',s=>{s[4].Assign[1].BinaryOp[0].Mul='Wrap';},'unsupported numeric product operation'],
  ['reverse','range-low',s=>{s[4].Assign[1].BinaryOp[1].Const.Untagged.kind.Integer.Signed[1]='-2147483649';},'invalid i32 literal'],
  ['increment','negzero',s=>{literal(s).kind.Integer.Signed[1]='-0';},'mistyped or noncanonical i32 literal'],
  ['invert','witness',s=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;},'payload Copy witness mismatch'],
  ['invert','place',s=>{s[3].Assign[1].UnaryOp[1].Move.kind.Local=1;},'payload local annotation mismatch'],
  ['scale','integer-not',s=>{s[4].Assign[1]={UnaryOp:['Not',s[4].Assign[1].BinaryOp[1]]};},'expected a Boolean product operand'],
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
  for(const [name,tag,edit,reason] of mutations) {
    const doc=load(input),d=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const s=d.body.Structured.body.statements.map(t=>t.kind);
    const start=JSON.stringify(doc);
    edit(s);
    assert.notEqual(JSON.stringify(doc),start,tag);
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    const p=run(app,[save(file(id+'.llbc'),doc),js,file(width+'-all.json')],{PATH:''});
    refusal(p,id,'LLBC emission failed: payload function '+d.def_id+': '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.observations,448);
assert.equal(report.panics,120);
assert.equal(report.invalid,288);
assert.equal(report.histories,8);
assert.equal(report.cuts,64);
assert.equal(report.late,2);
assert.equal(report.refused.length,22);
const sourceProof=read(join(root,'proof/ProductOperators.lean'));
const condition='checked (1073741824 * 2) = none := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('EarlyOverflow.lean'),sourceProof.replace(condition,'checked (1073741823 * 2) = none := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'early overflow');
save(file('EarlyOverflow.log'),diagnostic);
const errors=[...diagnostic.matchAll(/EarlyOverflow\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'first_overflow');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);

console.log('Record operators',report.observations,'native comparisons including',report.panics,'panics,',
  report.invalid,'invalid calls,',report.cuts,'injected exceptions and',report.refused.length,'LLBC refusals');
