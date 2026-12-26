// Check nested Option returns using native Rust and the frozen CLI.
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
const source='tools/cli_equivalence/option_fields.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,32);
const names=['maybe','flag'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,refused:[]};
function check(name,before,after){
  const key=name==='maybe'?'n':'enabled';
  for(const [n,b,x,row,flags] of rows){
    const args=name==='maybe'?[n,b]:[x,b,n];
    const expected=name==='maybe'?row:flags;
    for(const fn of [before,after]){
      const result=fn(...args),next=fn(...args);
      assert.deepEqual(result,expected);
      assert.notEqual(result,next);
      if(result[key]!==null){
        assert.notEqual(result[key],next[key]);
        result[key].value='mutated';
      }
      result[key]=null;
      assert.deepEqual(next,expected);
    }
    report.observations++;
  }
  for(const bad of [-1,2**32,1.2,null,undefined,'1',1n,NaN,true]){
    const args=name==='maybe'?[bad,true]:[true,true,bad];
    for(const fn of [before,after])assert.throws(()=>fn(...args),{name:'RangeError',message:'Expected a Rust u32'});
    report.invalid++;
  }
  for(const bad of [null,0,1,{},'true',undefined]){
    const args=name==='maybe'?[0,bad]:[bad,true,0];
    for(const fn of [before,after])assert.throws(()=>fn(...args),{name:'TypeError',message:'Expected a Rust bool'});
    report.invalid++;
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
  const config=file(width+'-maybe.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const [name,bin,policy] of [
    ['plain',direct,{export_only:['maybe']}],
    ['strict',strict,{owned_collections:true,export_only:['maybe']}],
  ]){
    const id=width+'-'+name,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,save(file(id+'.json'),policy)],{PATH:''}),id,
      'LLBC emission failed: unsupported shared record layout',pair(js));
    report.refused.push(id);
  }
  for(const [tag,reason,edit] of [
    ['copy','invalid optional record Copy witness',s=>{s[3].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['some','Option constructor variant or arity mismatch',(_,a)=>{a[0].Adt[1]=0;}],
    ['arity','Option constructor variant or arity mismatch',(_,a)=>{a[1].length=0;}],
    ['duplicate','Option constructor variant or arity mismatch',(_,a)=>{a[1].push(a[1][0]);}],
    ['none','Option constructor variant or arity mismatch',s=>{s[4].Switch.branches[1].statements[0].kind.Assign[1].Aggregate[0].Adt[1]=1;}],
  ]){
    const doc=load(input);
    const s=doc.translated.fun_decls[20].Ok.body.Structured.body.statements.map(x=>x.kind);
    edit(s,s[4].Switch.branches[0].statements[2].kind.Assign[1].Aggregate);
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.observations,384);
assert.equal(report.invalid,180);
assert.equal(report.refused.length,14);
const sourceProof=read(join(root,'proof/OptionalRecordBoundary.lean'));
const condition='(2, 0, some (1, false)) := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('MissingField.lean'),sourceProof.replace(condition,'(2, 0, none) := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'lost false field');
save(file('MissingField.log'),diagnostic);
const errors=[...diagnostic.matchAll(/MissingField\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'false_is_present');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Optional fields',report.observations,'native comparisons,',report.invalid,
  'invalid calls,',report.refused.length,'LLBC refusals and lost field rejected');
