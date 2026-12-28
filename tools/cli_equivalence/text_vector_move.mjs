// Compare direct moves, native contents, live validation reads and receiver identity.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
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
const source='tools/cli_equivalence/text_vector_move.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const decode=bytes=>new TextDecoder('utf-8',{fatal:true}).decode(Uint8Array.from(bytes));
const rows=success(run(file('native'),[]),'native execution').trim().split('\n')
  .map(line=>JSON.parse(line).map(items=>items.map(decode)));
assert.equal(rows.length,5);
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,strict:[],refused:[]};

function observe(fn,lengths,cut=-1){
  const token={},trace=[],target=['first','second','third'];
  let tests=0,answer,error;
  const proxy=new Proxy(target,{get(t,k){
    trace.push(k);
    if(k==='0')t[1]='changed';
    if(trace.length-1===cut)throw token;
    return k==='length'?lengths[tests++]:t[k];
  }});
  try{answer=fn(proxy);}catch(e){error=e;}
  if(cut>=0)assert.equal(error,token);
  else{assert.equal(error,undefined);assert.equal(answer,proxy);}
  return {trace,target,throwIdentity:error===token};
}

function check(before,after,width,id){
  for(const [input,expected] of rows){
    for(const fn of [before,after]){
      const words=[...input];
      const result=fn(words);
      assert.equal(result,words);
      assert.deepEqual(result,expected);
      words[0]='alias';
      assert.equal(result[0],'alias');
      const frozen=Object.freeze([...input]);
      assert.equal(fn(frozen),frozen);
    }
    report.observations++;
  }
  for(const bad of [null,0,'a',{},new Uint8Array(),[undefined],['ok',false],['\ud800'],['\udfff'],new Array(1),[new String('x')]]){
    for(const fn of [before,after])assert.throws(()=>fn(bad),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid++;
  }
  for(const lengths of [[0],[2,2,2],[3,0],[1,3,3,3],[4294967295,0]]){
    const oracle=observe(before,lengths);
    assert.deepEqual(observe(after,lengths),oracle);
    assert.equal(oracle.trace.length,2*lengths.length-1);
    report.histories++;
    for(let cut=0;cut<oracle.trace.length;cut++){
      assert.deepEqual(observe(after,lengths,cut),observe(before,lengths,cut));
      report.cuts++;
    }
  }
  // Non-integral and out-of-domain proxy lengths are a recorded
  // admission difference. Never pass those observations off as parity.
  for(const length of [-1,1.5,2**32,2**53]){
    const oracle=observe(before,[length,0]);
    if(length===2**32&&width==='host'){
      assert.deepEqual(observe(after,[length,0]),oracle);
      continue;
    }
    let reads=0;
    const input=new Proxy(['a'],{get(_,k){assert.equal(k,'length');reads++;return length;}});
    assert.throws(()=>after(input),{name:'TypeError',message:'Invalid Rust value'});
    assert.equal(reads,1);
    report.strict.push({id,length,legacy:oracle.trace});
  }
}
for(const width of ['host','wasm32']){
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse','send']){
    const all=['send','make','number'];
    const selected=selection==='all'?all:selection==='reverse'?all.toReversed():[selection];
    const prefix=width+'-'+selection,path=side=>file(prefix+'-'+side+'.mjs');
    const spec=save(file(prefix+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    for(const [side,bin] of [['old',old],['direct',direct],['reviewed',app],['repeat',app]]){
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
    if(selection!=='send')for(const mod of [before,after]){
      assert.deepEqual(mod.make('🧪'),['🧪']);
      assert.equal(mod.number(42),42);
    }
    check(before.send,after.send,width,prefix);
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  const config=file(width+'-send.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const [mode,bin,spec] of [
    ['plain',direct,save(file(width+'-plain.json'),{export_only:['send']})],
    ['strict',strict,config],
  ]){
    const id=width+'-'+mode,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,spec],{PATH:''}),id,
      'LLBC emission failed: owned Vec transfer requires fresh matching locals',pair(js));
    report.refused.push(id);
  }
  const move='expected one direct text vector move',drop='expected exact text vector drop and unwind';
  for(const [label,reason,edit] of [
    ['region',move,(_,f)=>{f.body.Structured.bound_body_regions=2;}],
    ['formal',move,(_,f)=>{f.body.Structured.locals.locals[1].mutable=true;}],
    ['slot',move,(_,f)=>{f.body.Structured.locals.locals[0].index=1;}],
    ['live',move,s=>{s[0].StorageLive=1;}],
    ['receiver',move,s=>{s[1].Assign[0].kind.Local=1;}],
    ['operand',move,s=>{s[1].Assign[1].Use[0].Move.kind.Local=0;}],
    ['exact',move,s=>{s[1].Assign[1].Use[1]='No';}],
    ['place',drop,s=>{s[2].Drop.place.kind.Local=0;}],
    ['glue','unknown conditional Vec drop glue',(s,f)=>{s[2].Drop.fn_ptr.kind.Fun=f.def_id;}],
    ['allocator','conditional Vec drop instantiation mismatch',s=>{s[2].Drop.fn_ptr.generics.types.reverse();}],
    ['late',drop,s=>{s[2].Drop.fn_ptr.generics.regions[0].Body=1;}],
    ['release',drop,s=>{s[2].Drop.kind='Precise';}],
    ['cleanup',drop,s=>{s[2].Drop.on_unwind.statements[0].kind.StorageDead=0;}],
    ['resume',drop,s=>{s[2].Drop.on_unwind.statements[1].kind='Return';}],
    ['retire',move,s=>{s[3].StorageDead=0;}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='send'&&d.item_meta.is_local);
    edit(f.body.Structured.body.statements.map(x=>x.kind),f);
    assert.notDeepEqual(doc,load(input));
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,6);
assert.equal(report.observations,30);
assert.equal(report.invalid,66);
assert.equal(report.histories,30);
assert.equal(report.cuts,114);
assert.equal(report.strict.length,21);
assert.equal(report.refused.length,34);
const sourceProof=read(join(root,'proof/TextVectorTransfer.lean'));
const condition='= some (.ok 7,2) := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('CopiedArray.lean'),sourceProof.replace(condition,'= some (.ok 8,2) := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'replacement array after validation');
save(file('CopiedArray.log'),diagnostic);
const errors=[...diagnostic.matchAll(/CopiedArray\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'changing_length');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Moved text vectors',report.observations,'native pairs,',report.invalid,'invalid calls,',
  report.histories,'receiver histories,',report.cuts,'throw prefixes and',report.refused.length,'refusals and',report.strict.length,'stricter proxy observations');
