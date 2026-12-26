// Checked Vec<u32> reads through both owning and shared-reference receivers.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireLeanRejection} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(x=>resolve(x));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
const profile=load(join(build,'package/package.json'));
assert.equal(hash(app),profile.reviewed);
assert.equal(hash(direct),profile.standalone);
const file=name=>join(out,name);
const options=['--edition=2024','-C','overflow-checks=on'];
const source='tools/cli_equivalence/vector_index.rs';
const names=['lookup','at','shared'];
const report={source:hash(source),old:hash(old),candidate:hash(app),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const contracts=new Contracts(out);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,36);
const panic={name:'Error',message:'Rust panic'};
const invalid={name:'TypeError',message:'Invalid Rust value'};
const range={name:'RangeError',message:'Expected a Rust u32'};
const max=0xffffffff;
function stable(api,name) {
  for(const [v,i,...expected] of rows) {
    const f=api[name], got=expected[names.indexOf(name)];
    if(got===null) assert.throws(()=>f([...v],i),panic);
    else assert.equal(f([...v],i),got);
  }
  assert(Object.is(api[name]([-0],-0),-0));
  for(const bad of [undefined,1n,-1,true,1.5,max+1,{valueOf(){assert.fail('coercion')}}]) {
    assert.throws(()=>api[name]([bad],bad),invalid);
    if(name!=='shared') assert.throws(()=>api[name]([],bad),range);
  }
}
function history(api,name,mode,cut) {
  let visits=0;
  const token={},trace=[];
  const array=new Proxy([8,9],{get(target,key){
    trace.push(key);
    if(trace.length===cut) throw token;
    if(key==='length') {
      visits++;
      if(visits===4) {
        if(mode==='shrink') return 0;
        if(mode==='grow') return 5;
      }
    } else if(visits>=4) return 33;
    return target[key];
  }});
  let result;
  try { result=api[name](array,mode==='grow'?4:1); }
  catch(e) {
    if(e===token) result='thrown';
    else {assert.equal(e.name,panic.name);assert.equal(e.message,panic.message);result='bounds';}
  }
  if(cut) assert.equal(result,'thrown');
  else {
    assert.equal(result,mode==='shrink'?'bounds':33);
    assert.deepEqual(trace,['length','0','length','1','length','length',
      ...(mode==='shrink'?[]:[name==='shared'?'0':mode==='grow'?'4':'1'])]);
  }
  return {result,trace};
}
function high(api,name,limit,expected) {
  const trace=[];
  const receiver=new Proxy([],{get(_a,k){
    trace.push(k);
    if(k==='length') return trace.length===1?0:limit;
    assert.equal(k,String(max));
    return 42;
  }});
  if(expected) assert.throws(()=>api[name](receiver,max),expected);
  else assert.equal(api[name](receiver,max),42);
  assert.deepEqual(trace,expected?['length','length']:['length','length',String(max)]);
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const selected=selection==='all'?names:[selection],id=width+'-'+selection;
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const js=s=>file(id+'-'+s+'.mjs');
    for(const [label,exe] of [['old',old],['shared',app],['standalone',direct],['repeat',app]]) {
      const dest=js(label);
      absent(pair(dest));
      const p=run(exe,[input,dest,config],{PATH:''});
      assert.equal(success(p,id+' '+label),'');
      assert.equal(p.stderr,'');
    }
    matchPair(js('repeat'),js('shared'));
    matchPair(js('standalone'),js('shared'));
    const before=await moduleAt(js('old')),after=await moduleAt(js('shared'));
    contracts.compare(await contracts.surface(js('old'),selected),await contracts.surface(js('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    for(const name of selected) {
      stable(before,name);
      stable(after,name);
      report.native+=rows.length;
      for(const mode of ['fresh','shrink','grow']) {
        const ref=history(before,name,mode);
        assert.deepEqual(history(after,name,mode),ref);
        report.histories++;
        for(let cut=1;cut<=ref.trace.length;cut++) {
          assert.deepEqual(history(after,name,mode,cut),history(before,name,mode,cut));
          report.cuts++;
        }
      }
      if(name!=='shared') {
        for(const api of [before,after]) high(api,name,max,panic);
        high(before,name,max+1,null);
        high(after,name,max+1,width==='host'?null:invalid);
      }
    }
    report.pairs[id]={input:digest,legacy:artifacts(js('old')),shared:artifacts(js('shared'))};
  }
  const flow='word vector move, borrow or result mismatch';
  const receiver='expected a closed word vector receiver';
  const cleanup='word vector release or unwind mismatch';
  const call='word vector call or instantiation mismatch';
  for(const [name,label,reason,change] of [
    ['lookup','cast',flow,(_,s)=>{s[7].Assign[1].UnaryOp[0].Cast.Scalar.Integer.Unsigned='U32';}],
    ['lookup','copy',flow,(_,s)=>{s[6].Assign[1].Use[0].Copy[0].kind.Local=0;}],
    ['lookup','overwrite',flow,(_,s)=>{s[8].StorageDead=5;}],
    ['lookup','region',call,(_,s)=>{s[9].Call.call.func.Regular.generics.regions[0].Body=8;}],
    ['lookup','drop',cleanup,(_,s)=>{s[14].Drop.place.kind.Local=2;}],
    ['lookup','unwind',cleanup,(_,s)=>{s[9].Call.on_unwind.statements.shift();}],
    ['at','mutable',receiver,d=>{d.signature.inputs[0].Untagged.Ref[2]='Mut';}],
    ['at','origin',flow,(_,s)=>{s[3].Assign[1].Ref.place.kind.Projection[0].kind.Local=2;}],
    ['at','index',call,(_,s)=>{s[9].Call.call.args[1].Move.kind.Local=6;}],
    ['at','panic',cleanup,(_,s)=>{s[9].Call.on_unwind.statements.pop();}],
    ['at','witness',call,(_,s)=>{s[9].Call.call.func.Regular.generics.trait_refs[0].skip_binder.Untagged.kind.TraitImpl.id=999;}],
    ['shared','binder',receiver,d=>{d.generics.regions[0].late_bound=false;}],
    ['shared','projection',flow,(_,s)=>{s[5].Assign[1].Use[0].Copy[0].kind.Projection[0].kind.Local=1;}],
  ]) {
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    change(decl,decl.body.Structured.body.statements.map(step=>step.kind));
    const id=width+'-bad-'+name+'-'+label;
    const js=file(id+'.mjs'),src=save(file(id+'.llbc'),doc);
    refusal(run(app,[src,js,file(width+'-'+name+'.json')],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveWordVectors.lean'));
const test=': widen 4294967295 wide = 4294967295';
assert.equal(model.split(test).length,2);
const changed=save(file('Truncated.lean'),model.replace(test,': widen 4294967295 wide % 4294967295 = 4294967295'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'truncated word index');
save(file('Truncated.log'),log);
assert.equal(log.match(/\.lean:\d+:\d+: error/g)?.length,2);
for(const width of ['true','false']) {
  assert(log.includes('widen 4294967295 '+width+' % 4294967295 = 4294967295\nis false'));
}
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.refused.length,26);
assert.equal(report.native,432);
save(file('report.json'),report);
console.log('Indexed vectors',report.native,'native comparisons,',report.histories,'histories,',
  report.cuts,'exception cuts,',report.refused.length,'refusals');
