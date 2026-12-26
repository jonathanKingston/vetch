// Check parameter and branch order in a borrowed text Result using native Rust and the frozen CLI.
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
const source='tools/cli_equivalence/text_result_flow.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,192);
const names=['word_last','word_middle','word_first','flag_last','flag_first','text_last','literal','swapped'];
const layouts=['sbn','snb','nbs','nsb','bsn','bns','sb','bs'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,zero:0,refused:[]};
const guards={
  s:{name:'TypeError',message:'Invalid Rust value'},
  b:{name:'TypeError',message:'Expected a Rust bool'},
  n:{name:'RangeError',message:'Expected a Rust u32'},
};
const decode=x=>new TextDecoder('utf-8',{fatal:true}).decode(Uint8Array.from(x));
function check(name,before,after){
  const idx=names.indexOf(name),order=layouts[idx];
  const args=(s,b,n)=>Array.from(order,k=>({s,b,n})[k]);
  for(const [i,bytes,b,e,ok,data] of rows){
    if(i!==idx)continue;
    const expected=ok?{ok:decode(data)}:{err:data};
    for(const fn of [before,after])assert.deepEqual(fn(...args(decode(bytes),b,e)),expected);
    report.observations++;
  }
  for(let j=0;j<order.length;j++){
    const input=args('x',true,17);
    for(let k=j;k<order.length;k++)input[k]=null;
    for(const fn of [before,after])assert.throws(()=>fn(...input),guards[order[j]]);
    report.invalid++;
  }
  if(order.includes('n')){
    for(const b of [true,false]){
      const input=args('x',b,-0);
      const want=before(...input);
      assert.deepEqual(after(...input),want);
      if('err' in want)assert(Object.is(want.err,-0));
      report.zero++;
      for(const bad of [-1,4294967296,1.5,NaN,Infinity,1n]){
        for(const fn of [before,after])assert.throws(()=>fn(...args('x',b,bad)),guards.n);
        report.invalid++;
      }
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
    for(const name of selected)check(name,before[name],after[name]);
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  const shape='expected an exact conditional text Result';
  const exit='expected exact text Result cleanup';
  const no=s=>s[3].Switch.branches[1].statements.map(x=>x.kind);
  for(const [name,label,reason,edit] of [
    ['word_last','bad-copy',shape,s=>{no(s)[1].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=99999;}],
    ['word_last','wrong-input',shape,s=>{no(s)[1].Assign[1].Use[0].Copy[0].kind.Local=2;}],
    ['word_middle','wrong-output',shape,s=>{s[6].Assign[1].Aggregate[1][0].Move.kind.Local=3;}],
    ['word_middle','late-guard',shape,s=>{s[2].Assign[1].Use[0].Copy[0].kind.Local=1;}],
    ['word_first','late-drop',exit,s=>{s[7].Call.on_unwind.statements[0].kind.StorageDead=2;}],
    ['flag_last','unwind',exit,s=>{no(s)[6].Drop.on_unwind.statements[2].kind.StorageDead=2;}],
    ['flag_first','predicate',shape,s=>{s[3].Switch.data.fallback=1;}],
    ['text_last','retag',shape,s=>{no(s)[5].Assign[1].Aggregate[0].Adt[1]=1;}],
    ['literal','assignment',shape,s=>{s[4].Assign[1].Aggregate[1][0].Const.Untagged.kind.Integer.Unsigned[1]='-1';}],
    ['swapped','order',shape,(_,f)=>{f.signature.inputs.reverse();}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    edit(f.body.Structured.body.statements.map(x=>x.kind),f);
    assert.notDeepEqual(doc,load(input));
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,file(width+'-all.json')],{PATH:''}),id,
      'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,20);
assert.equal(report.observations,1152);
assert.equal(report.invalid,564);
assert.equal(report.zero,72);
assert.equal(report.refused.length,20);
const sourceProof=read(join(root,'proof/TextResultFlow.lean'));
const condition='(17 : UInt32) = .error 17 := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('WrongError.lean'),sourceProof.replace(condition,'(17 : UInt32) = .error 18 := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'lost error code');
save(file('WrongError.log'),diagnostic);
const errors=[...diagnostic.matchAll(/WrongError\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'inverted_guard');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Text Result orders',report.observations,'native pairs,',report.invalid,'invalid calls,',
  report.zero,'signed-zero comparisons and',report.refused.length,'refusals');
