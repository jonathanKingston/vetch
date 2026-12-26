// Check borrowed vector fields using native Rust and the frozen CLI.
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
const source='tools/cli_equivalence/vector_field.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,12);
const names=['head','enabled'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,refused:[]};
// Guard and actual borrow must observe different getter results. Both
// length and element access use the second array even during reentry.
function observe(fn,i,empty,cut=0){
  const log=[],fault={};
  const step=k=>{log.push(k);if(log.length===cut)throw fault;};
  const key=i?'bits':'numbers';
  const wrapped=(values,label)=>new Proxy(values,{
    get(a,k){
      step(label+' '+k);
      if(k==='length'&&label==='borrow'){
        assert.equal(fn({[key]:i?[false,false]:[17]}),i?false:17);
        step('reentered');
      }
      return Reflect.get(a,k);
    },
  });
  const previous=wrapped(i?[false,false]:[12],'before');
  const next=wrapped(empty?[]:i?[false,true]:[89],'borrow');
  let reads=0;
  const obj=new Proxy({[key]:previous},{
    getOwnPropertyDescriptor(t,k){step('own '+k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      assert.equal(k,key);
      step('get '+k);
      assert(reads<2);
      return ++reads===1?t[k]:next;
    }
  });
  try{
    const value=fn(obj);
    assert(!cut&&!empty);
    assert.equal(reads,2);
    assert.equal(value,i?true:89);
    return {log,value};
  }catch(e){
    if(cut)assert.equal(e,fault);
    else {
      assert(empty);
      assert.equal(e.name,'Error');
      assert.equal(e.message,'Rust panic');
    }
    return {log,failed:true};
  }
}
function check(name,before,after){
  const i=names.indexOf(name),key=i?'bits':'numbers';
  for(const [n,b,result,flag] of rows){
    const input=Object.freeze({[key]:Object.freeze(i?[!b,b]:[n,4])});
    for(const fn of [before,after])assert.equal(fn(input),i?flag:result);
    report.observations++;
  }
  for(const bad of [null,{},[],{[key]:null},{[key]:{}},{[key]:i?[true,0]:[1,-1]},Object.create({[key]:[]})]){
    for(const fn of [before,after])assert.throws(()=>fn(bad),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid++;
  }
  for(const empty of [false,true]){
    const want=observe(before,i,empty);
    assert.deepEqual(observe(after,i,empty),want);
    report.histories++;
    for(let k=1;k<=want.log.length;k++){
      const prefix=observe(before,i,empty,k);
      assert.deepEqual(prefix.log,want.log.slice(0,k));
      assert.deepEqual(observe(after,i,empty,k),prefix);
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
  const config=file(width+'-head.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const [name,bin,policy] of [
    ['plain',direct,{export_only:['head']}],
    ['strict',strict,{owned_collections:true,export_only:['head']}],
  ]){
    const id=width+'-'+name,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,save(file(id+'.json'),policy)],{PATH:''}),id,
      'LLBC emission failed: storage plan refuses public or returned references',pair(js));
    report.refused.push(id);
  }
  const flow='word vector move, borrow or result mismatch';
  const call='word vector call or instantiation mismatch';
  const root='expected a closed word vector receiver';
  for(const [tag,reason,edit] of [
    ['private',root,(_,f)=>{f.attr_info.public=false;}],
    ['rename',root,(_,f)=>{f.attr_info.rename='renamed';}],
    ['projection',flow,s=>{s[3].Assign[1].Ref.place.kind.Projection[1].Field[1]=1;}],
    ['borrow',flow,s=>{s[3].Assign[1].Ref.kind='Mut';}],
    ['copy',flow,s=>{s[5].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
    ['region',call,s=>{s[4].Call.call.func.Regular.generics.regions[0].Body=8;}],
    ['index',call,s=>{s[4].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='4294967295';}],
    ['destination',call,s=>{s[4].Call.dest.kind.Local=1;}],
    ['cleanup','word vector release or unwind mismatch',s=>{s[4].Call.on_unwind.statements.shift();}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='head');
    const field=doc.translated.type_decls[f.signature.inputs[0].Untagged.Ref[1].Untagged.Adt.id].Ok.kind.Struct[0];
    edit(f.body.Structured.body.statements.map(x=>x.kind),field);
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.observations,144);
assert.equal(report.invalid,84);
assert.equal(report.refused.length,22);
assert.equal(report.histories,24);
assert.equal(report.cuts,228);
save(file('report.json'),report);
console.log('Borrowed vector fields',report.observations,'native comparisons,',report.invalid,'invalid calls,',
  report.histories,'proxy histories,',report.cuts,'exception prefixes and',report.refused.length,'refusals');
