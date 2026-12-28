// Check live record removals using native Rust and the frozen CLI.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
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
const source='tools/cli_equivalence/row_removal.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,20);
const names=['front','second'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,refused:[]};
// Observe the receiver, method lookup, original item identity and state on
// each exceptional edge. No property inspection of the returned item.
function observe(fn,i,shrink=false,cut=0){
  const log=[],fault={};
  const step=k=>{log.push(k);if(log.length===cut)throw fault;};
  const first={enabled:true,position:12},second={enabled:false,position:3};
  const data=[first,second],selected=data[i];
  let reads=0;
  const receiver=new Proxy(data,{
    get(a,k){
      step('get '+k);
      if(k==='length'&&++reads===4&&shrink)return i;
      if(k==='splice')return function(index,count){
        assert.equal(this,receiver);
        assert.deepEqual([index,count],[i,1]);
        step('call');
        const removed=a.splice(index,count);
        step('removed');
        return {get 0(){
          step('capture');
          const nested=[first,second];
          assert.equal(fn(nested),selected);
          step('returned');
          return removed[0];
        }};
      };
      if(k==='0'||k==='1')return new Proxy(a[k],{
        getOwnPropertyDescriptor(t,p){step(k+' has '+p);return Reflect.getOwnPropertyDescriptor(t,p);},
        get(t,p){step(k+' read '+p);return t[p];},
      });
      return Reflect.get(a,k);
    }
  });
  try{
    const value=fn(receiver);
    assert.equal(value,selected);
    assert(!cut&&!shrink);
    return {log,data};
  }catch(e){
    if(cut)assert.equal(e,fault);
    else {
      assert(shrink);
      assert.equal(e.name,'Error');
      assert.equal(e.message,'Rust panic');
    }
    return {log,data,failed:true};
  }
}
function check(name,before,after){
  const index=names.indexOf(name);
  for(const [i,n,b,x,y,z,t] of rows){
    if(i!==index)continue;
    for(const fn of [before,after]){
      const data=[{enabled:b,position:n},{enabled:!b,position:5}];
      const original=data.slice(),picked=fn(data);
      assert.equal(picked,original[index]);
      assert.equal(data[0],original[1-index]);
      assert.deepEqual(picked,{enabled:x,position:y});
      assert.deepEqual(data,[{enabled:z,position:t}]);
    }
    report.observations++;
  }
  for(const fn of [before,after]){
    const row={enabled:true,position:7};
    const alias=[row,row];
    assert.equal(fn(alias),row);
    assert.equal(alias[0],row);
    assert.throws(()=>fn([]),{name:'Error',message:'Rust panic'});
    // The guarded rows and the one returned by splice can differ.
    const returned=new Proxy(row,{get(){assert.fail('unexpected field read after splice');}});
    const changed=[row,row];
    changed.splice=function(i,k){
      assert.equal(this,changed);
      assert.deepEqual([i,k],[index,1]);
      Array.prototype.splice.call(this,i,k);
      return [returned];
    };
    assert.equal(fn(changed),returned);
    assert.equal(changed.length,1);
  }
  for(const bad of [null,{},[null],[{enabled:true}],[{position:1,enabled:0}],[{position:2**32,enabled:true}]]){
    for(const fn of [before,after])assert.throws(()=>fn(bad),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid++;
  }
  for(const short of [false,true]){
    const expected=observe(before,index,short);
    assert.deepEqual(observe(after,index,short),expected);
    assert.equal(expected.data.length,short?2:1);
    report.histories++;
    for(let k=1;k<=expected.log.length;k++){
      const prefix=observe(before,index,short,k);
      assert.deepEqual(prefix.log,expected.log.slice(0,k));
      assert.equal(prefix.data.length,prefix.log.includes('removed')?1:2);
      assert.deepEqual(observe(after,index,short,k),prefix);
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
    matchPair(path('reviewed'),path('repeat'));
    matchPair(path('reviewed'),path('direct'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('reviewed'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const before=await moduleAt(path('old')),after=await moduleAt(path('reviewed'));
    assert.deepEqual(Object.keys(after).sort(),[...selected].sort());
    for(const name of selected) check(name,before[name],after[name]);
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  const config=file(width+'-front.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const [name,bin,policy] of [
    ['plain',direct,{export_only:['front']}],
    ['strict',strict,{owned_collections:true,export_only:['front']}],
  ]){
    const id=width+'-'+name,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,save(file(id+'.json'),policy)],{PATH:''}),id,
      'LLBC emission failed: Vec::len requires an immutable vector borrow',pair(js));
    report.refused.push(id);
  }
  const flow='word vector move, borrow or result mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [tag,reason,edit] of [
    ['borrow',flow,s=>{s[2].Assign[1].Ref.kind='Shared';}],
    ['callee',call,(_,c)=>{c.call.func.Regular.kind.Fun=99999;}],
    ['element',call,(_,c)=>{c.call.func.Regular.generics.types[0]=c.call.func.Regular.generics.types[1];}],
    ['index',call,(_,c)=>{c.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='4294967295';}],
    ['spelling',call,(_,c)=>{c.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='00';}],
    ['region',call,(_,c)=>{c.call.func.Regular.generics.regions[0].Body=2;}],
    ['destination',call,(_,c)=>{c.dest.kind.Local=1;}],
    ['cleanup','word vector release or unwind mismatch',(_,c)=>{c.on_unwind.statements.shift();}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='front');
    const steps=f.body.Structured.body.statements.map(x=>x.kind);
    edit(steps,steps[3].Call);
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.observations,120);
assert.equal(report.invalid,72);
assert.equal(report.refused.length,20);
assert.equal(report.histories,24);
assert.equal(report.cuts,492);
save(file('report.json'),report);
console.log('Record removal',report.observations,'native comparisons,',report.invalid,'invalid calls,',
  report.histories,'proxy histories,',report.cuts,'exception prefixes and',report.refused.length,'refusals');
