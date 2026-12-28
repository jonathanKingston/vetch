// Check optional primitive vectors using native Rust and the frozen CLI.
import { llbcDecls } from '../llbc.mjs';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2,6).map(s=>resolve(s));
const flags=process.argv[6]==='--bool';
assert.equal(process.argv.length,flags?7:6);
mkdirSync(out);
const file=n=>join(out,n);
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
const packageInfo=load(join(build,'package/package.json'));
assert.equal(hash(app),packageInfo.reviewed);
assert.equal(hash(direct),packageInfo.standalone);
const contracts=new Contracts(out);
const source=flags?'tools/cli_equivalence/optional_bool_vector.rs':'tools/cli_equivalence/optional_vector.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,flags?4:12);
const names=['first','next'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,refused:[]};
// Guard and actual borrow must observe different getter results. Both
// length and element access use the second array even during reentry.
function observe(fn,i,empty,cut=0){
  const log=[],fault={};
  const step=k=>{log.push(k);if(log.length===cut)throw fault;};
  const key='value';
  const wrapped=(values,label)=>new Proxy(values,{
    get(a,k){
      step(label+' '+k);
      if(k==='length'&&label==='borrow'){
        const nested=flags?[false,true]:[17,18];
        assert.equal(fn({[key]:nested}),nested[i]);
        step('reentered');
      }
      return Reflect.get(a,k);
    },
  });
  const previous=wrapped(flags?[false,true]:[12,13],'before');
  const observed=flags?[true,false]:[89,90];
  const next=wrapped(empty?[]:observed,'borrow');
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
    assert.equal(value,observed[i]);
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
  const i=names.indexOf(name),key='value';
  for(const [n,b,result,flag,noneFirst,noneNext] of rows){
    const input=Object.freeze({[key]:Object.freeze([n,b])});
    for(const fn of [before,after]){
      assert.equal(fn(null),i?noneNext:noneFirst);
      assert.equal(fn(input),i?flag:result);
    }
    report.observations++;
  }
  for(const bad of [undefined,{},[],{[key]:null},{[key]:{}},{[key]:flags?[true,0]:[1,-1]},Object.create({[key]:[]})]){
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
  const config=file(width+'-first.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const [name,bin,policy] of [
    ['plain',direct,{export_only:['first']}],
    ['strict',strict,{owned_collections:true,export_only:['first']}],
  ]){
    const id=width+'-'+name,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,save(file(id+'.json'),policy)],{PATH:''}),id,
      'LLBC emission failed: wire Vec::index requires exact shared usize and Global allocator instantiation',pair(js));
    report.refused.push(id);
  }
  const flow='word vector move, borrow or result mismatch';
  const call='word vector call or instantiation mismatch';
  const cleanup='word vector release or unwind mismatch';
  for(const [tag,reason,edit] of [
    ['discriminant',flow,(_,d)=>{d.branches[1][1]=0;}],
    ['fallback',flow,(_,d)=>{d.fallback=0;}],
    ['literal',flow,(_,__,n)=>{
      const kind=n.Assign[1].Use[0].Const.Untagged.kind;
      if(flags)kind.Bool=0;
      else kind.Integer.Unsigned[1]='00';
    }],
    ['move',flow,s=>{s[1].Assign[1].Use[0].Move.kind.Projection[1].Field[0]=0;}],
    ['borrow',flow,s=>{s[4].Assign[1].Ref.kind='Mut';}],
    ['copy',flow,s=>{s[6].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
    ['region',call,s=>{s[5].Call.call.func.Regular.generics.regions[0].Body=9;}],
    ['index',call,s=>{s[5].Call.call.args[1].Const.Untagged.kind.Integer.Unsigned[1]='4294967295';}],
    ['destination',call,s=>{s[5].Call.dest.kind.Local=1;}],
    ['normal-vector',cleanup,s=>{s[9].Drop.fn_ptr.generics.regions[0].Body=9;}],
    ['normal-option',cleanup,(_,__,___,drop)=>{drop.fn_ptr.generics.regions[0].Body=11;}],
    ['wrong-option-glue','known empty Option requires exact conditional drop glue',
      (s,_,__,drop)=>{drop.fn_ptr.kind=s[9].Drop.fn_ptr.kind;}],
    ['wrong-vector-glue','unknown conditional Vec drop glue',
      (s,_,__,drop)=>{s[9].Drop.fn_ptr.kind=drop.fn_ptr.kind;}],
    ['unwind-order',cleanup,s=>{s[5].Call.on_unwind.statements.reverse();}],
    ['inner-release',cleanup,s=>{s[5].Call.on_unwind.statements[0].kind.Drop.place.kind.Local=1;}],
    ['outer-release',cleanup,s=>{s[9].Drop.on_unwind.statements[0].kind.Drop.place.kind.Local=2;}],
    ['double-unwind',cleanup,s=>{s[5].Call.on_unwind.statements[1].kind.Drop.on_unwind.statements.pop();}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='first');
    const steps=f.body.Structured.body.statements.map(x=>x.kind);
    const sw=steps[1].Switch;
    edit(sw.branches[1].statements.map(x=>x.kind),sw.data,sw.branches[0].statements[0].kind,steps[2].Drop);
    assert.notDeepEqual(doc,load(input));
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.observations,flags?48:144);
assert.equal(report.invalid,84);
assert.equal(report.refused.length,38);
assert.equal(report.histories,24);
assert.equal(report.cuts,252);
if(flags){
  const model=read(join(root,'proof/LiveRecordVectors.lean'));
  const expected='(.ok false, 1) := by rfl';
  assert.equal(model.split(expected).length,2);
  const source=save(file('LostFlag.lean'),model.replace(expected,'(.ok true, 1) := by rfl'));
  const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,source]);
  const log=requireKernelFalseClaim(result,'lost false payload');
  save(file('LostFlag.log'),log);
  const errors=[...log.matchAll(/LostFlag\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
  assert.equal(errors.length,1);
  assert.match(errors[0][2],/Tactic .rfl. failed/);
  assert.equal([...model.split('\n').slice(0,Number(errors[0][1])).join('\n').matchAll(/^theorem (\w+)/gm)].at(-1)[1],'false_is_present');
}
save(file('report.json'),report);
console.log('Optional vectors',report.observations,'native input pairs (present and absent),',report.invalid,'invalid calls,',
  report.histories,'proxy histories,',report.cuts,'exception prefixes and',report.refused.length,'refusals');
