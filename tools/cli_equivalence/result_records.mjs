// Check record Result payloads using native Rust and the frozen CLI.
import { llbcDecls } from '../llbc.mjs';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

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
const source='tools/cli_equivalence/result_records.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
const signedRows=rows.splice(0,5);
assert.equal(rows.length,12);
const names=['point','failed','signed','signed_error'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,refused:[]};
// A different object on every guard read, then the body must capture
// the selected payload exactly once. The second tag check can switch arms.
function observe(fn,i,record,flip,cut=0){
  const log=[],fault={};
  const step=k=>{log.push(k);if(log.length===cut)throw fault;};
  const selected=i?'err':'ok',other=i?'ok':'err';
  const key=record?selected:other;
  let own=0,body=false;
  const result=new Proxy({[key]:0},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){
      step('own '+k);
      // Object.keys visits one field, then the guard and body each check ok.
      if(k==='ok'&&++own===(key==='ok'?3:2))body=true;
      if(body&&flip)return k===key?undefined:{enumerable:true,configurable:true,value:0};
      return Reflect.getOwnPropertyDescriptor(t,k);
    },
    get(t,k){
      const phase=body?'body':'guard';
      step(phase+' '+k);
      if(k!==selected)return i?17:false;
      return new Proxy({x:body?91:5,active:body},{
        getOwnPropertyDescriptor(t,k){step('field own '+k);return Reflect.getOwnPropertyDescriptor(t,k);},
        get(t,k){
          step(phase+' field '+k);
          if(body){
            assert.equal(fn({[selected]:{x:12,active:false}}),i?false:12);
            step('reentered');
          }
          return t[k];
        },
      });
    },
  });
  try{
    const value=fn(result);
    assert(!cut);
    const project=record!==flip;
    assert.equal(value,project?(i?true:91):(i?false:0));
    assert.equal(log.filter(x=>x==='body '+selected).length,project?1:0);
    assert(!log.includes('body '+other));
    return {log,value};
  }catch(e){
    assert(cut);
    assert.equal(e,fault);
    return {log,failed:true};
  }
}
// Each signed field read is checked in isolation. All four guard reads
// precede the one selected projection, even when a fresh record is returned.
const signedStats={pairs:0,invalid:0,cuts:0,strict:0};
function checkSigned(name,before,after){
  const ok=name==='signed',key=ok?'ok':'err';
  for(const [x,a,b,c,d] of signedRows){
    for(const fn of [before,after]){
      const p=Object.freeze({x});
      assert.equal(fn({ok:ok?p:9}),ok?a:c);
      assert.equal(fn({err:ok?9:p}),ok?b:d);
    }
    signedStats.pairs++;
  }
  const bad=[-0,-2147483649,2147483648,0.25,NaN,Infinity,1n,'0',null];
  for(const x of bad){
    for(const fn of [before,after])assert.throws(()=>fn({[key]:{x}}),{name:'TypeError',message:'Invalid Rust value'});
    signedStats.invalid++;
  }
  const trace=(fn,cut=0)=>{
    const log=[],fault={};
    let reads=0,rows=0;
    function step(k){log.push(k);if(log.length===cut)throw fault;}
    const result={get [key](){
      const row=++rows;
      step('row '+row);
      return {get x(){
        step('x '+row);
        return [-2147483648,-1,0,2147483647,-91][reads++];
      }};
    }};
    try{
      assert.equal(fn(result),-91);
      assert.equal(cut,0);
      assert.equal(reads,5);
    }catch(e){
      assert(cut);
      assert.equal(e,fault);
    }
    return log;
  };
  const expected=trace(before);
  assert.deepEqual(trace(after),expected);
  for(let i=1;i<=expected.length;i++){
    assert.deepEqual(trace(before,i),expected.slice(0,i));
    assert.deepEqual(trace(after,i),expected.slice(0,i));
    signedStats.cuts++;
  }
  // Invalid changing getters are stricter than the partial legacy tests.
  for(let i=1;i<=5;i++){
    let reads=0;
    const changing={get x(){return ++reads===i?-0:1;}};
    assert.throws(()=>after({[key]:changing}),{name:'TypeError',message:'Invalid Rust value'});
    assert.equal(reads,i);
    signedStats.strict++;
  }
}
function check(name,before,after){
  if(name==='signed'||name==='signed_error')return checkSigned(name,before,after);
  const i=names.indexOf(name),key=i?'err':'ok';
  for(const [x,active,a,b,c,d] of rows){
    const p=Object.freeze({x,active});
    for(const fn of [before,after]){
      assert.equal(fn({ok:i?x:p}),i?c:a);
      assert.equal(fn({err:i?p:active}),i?d:b);
    }
    report.observations++;
  }
  for(const bad of [null,{},[],{[key]:null},{[key]:{}},{[key]:{x:3,active:1}},
    {[key]:{x:-1,active:true}},{ok:0,err:0}]){
    for(const fn of [before,after])assert.throws(()=>fn(bad),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid++;
  }
  for(const record of [false,true])for(const flip of [false,true]){
    const want=observe(before,i,record,flip);
    assert.deepEqual(observe(after,i,record,flip),want);
    report.histories++;
    for(let k=1;k<=want.log.length;k++){
      const prefix=observe(before,i,record,flip,k);
      assert.deepEqual(prefix.log,want.log.slice(0,k));
      assert.deepEqual(observe(after,i,record,flip,k),prefix);
      report.cuts++;
    }
  }
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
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
    if(selection==='signed'||selection==='signed_error'){
      assert(!read(path('reviewed')).includes('guard_bound'));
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
  const config=file(width+'-point.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const [name,bin,policy] of [
    ['plain',direct,{export_only:['point']}],
    ['strict',strict,{owned_collections:true,export_only:['point']}],
  ]){
    const id=width+'-'+name,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,save(file(id+'.json'),policy)],{PATH:''}),id,
      'LLBC emission failed: ResultExport(FunctionId(0))',pair(js));
    report.refused.push(id);
  }
  const tag='Result input 20: wrong, duplicate or mistyped payload discriminant';
  for(const [label,reason,edit] of [
    ['local','invalid standard Result declaration',(_,r)=>{r.item_meta.is_local=true;}],
    ['variant','invalid standard Result declaration',(_,r)=>{r.kind.Enum[1].name='Other';}],
    ['tag',tag,s=>{s[1].Switch.data.branches[1][0].Untagged.kind.Discriminant[1]=0;}],
    ['foreign',tag,s=>{s[1].Switch.data.branches[0][0].Untagged.kind.Discriminant[0].id=9999;}],
    ['private','Result requires a public named record',(_,__,t)=>{t.kind.Struct[0].attr_info.public=false;}],
    ['copy','Result input 20: payload Copy witness mismatch',
      s=>{s[4].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
    ['wrong-field','Result input 20: unknown payload field',
      s=>{s[4].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=99;}],
    ['wrong-arm','Result input 20: Result projection outside selected arm',
      s=>{s[3].Assign[1].Use[0].Move.kind.Projection[1].Field[0]=1;}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='point');
    const a=f.signature.inputs[0].Untagged.Adt;
    const [r,t]=[a.id,a.generics.types[0].Untagged.Adt.id].map(id=>doc.translated.type_decls[id].Ok);
    edit(f.body.Structured.body.statements.map(x=>x.kind),r,t);
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,12);
assert.deepEqual(signedStats,{pairs:60,invalid:108,cuts:168,strict:60});
report.signed=signedStats;
console.log('Signed field Results',signedStats);
assert.equal(report.observations,144);
assert.equal(report.invalid,96);
assert.equal(report.refused.length,20);
assert.equal(report.histories,48);
assert.equal(report.cuts,696);
const sourceProof=read(join(root,'proof/LiveResultInputs.lean'));
const condition='(.ok (8, 9), 9) := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('StaleCapture.lean'),sourceProof.replace(condition,'(.ok (8, 8), 8) := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'stale field state');
save(file('StaleCapture.log'),diagnostic);
const errors=[...diagnostic.matchAll(/StaleCapture\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'moved_record');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Record Results',report.observations,'native input pairs (ok and err),',report.invalid,'invalid calls,',
  report.histories,'proxy histories,',report.cuts,'exception prefixes and',report.refused.length,'refusals');
