// Check borrowed text to owned Result using native Rust and the frozen CLI.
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
const source='tools/cli_equivalence/string_results.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,24);
const names=['copy_or_zero','copy_or_max'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,guards:0,refused:[]};
const decode=bytes=>new TextDecoder('utf-8',{fatal:true}).decode(Uint8Array.from(bytes));
function check(name,before,after) {
  const index=names.indexOf(name);
  for(const [i,bytes,b,ok,data] of rows){
    if(index!==i)continue;
    const text=decode(bytes);
    const expected=ok?{ok:decode(data)}:{err:data};
    for(const fn of [before,after]){
      const value=fn(text,b);
      assert.deepEqual(value,expected);
      value[ok?'ok':'err']=null;
      assert.deepEqual(fn(text,b),expected);
    }
    report.observations++;
  }
  for(const bad of [null,0,{},new String('x'),'\ud800','\udfff']){
    for(const fn of [before,after])for(const flag of [true,false,1])
      assert.throws(()=>fn(bad,flag),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid+=3;
  }
  for(const bad of [null,1,'',{},undefined]){
    for(const fn of [before,after])assert.throws(()=>fn('x',bad),{name:'TypeError',message:'Expected a Rust bool'});
    report.invalid++;
  }
  for(const fn of [before,after]){
    const saved=String.prototype.isWellFormed,fault={};
    let observations=0,caught;
    try {
      String.prototype.isWellFormed=function(){observations++;throw fault;};
      fn('x',false);
    } catch(e) {caught=e;} finally {String.prototype.isWellFormed=saved;}
    assert.equal(caught,fault);
    assert.equal(observations,1);
    report.guards++;
  }
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse',...names]) {
    const selected=selection==='all'?[...names,'keep_word']:selection==='reverse'?[...names].reverse():[selection];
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
    for(const name of selected){
      if(name==='keep_word'){
        for(const n of [0,42,4294967295])for(const mod of [before,after])assert.equal(mod[name](n),n);
      }else check(name,before[name],after[name]);
    }
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  const config=file(width+'-copy_or_zero.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const [name,bin,policy] of [
    ['plain',direct,{export_only:['copy_or_zero']}],
    ['strict',strict,{owned_collections:true,export_only:['copy_or_zero']}],
  ]){
    const id=width+'-'+name,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,save(file(id+'.json'),policy)],{PATH:''}),id,
      'LLBC emission failed: '+(name==='plain'?'expected a unique public monomorphic payload root':'scalar Core refuses statement/effect'),pair(js));
    report.refused.push(id);
  }
  const shape='expected an exact conditional text Result',loan='expected a checked String conversion loan';
  const cleanup='expected exact text Result cleanup';
  const early=s=>s[3].Switch.branches[1].statements[0].kind.Assign[1].Aggregate;
  for(const [label,reason,edit] of [
    ['local','invalid standard Result declaration',(_,r)=>{r.item_meta.is_local=true;}],
    ['variant','invalid standard Result declaration',(_,r)=>{r.kind.Enum[1].name='Other';}],
    ['region',shape,(_,__,f)=>{f.body.Structured.bound_body_regions=12;}],
    ['source',shape,s=>{s[6].Assign[1].Use[0].Copy[0].kind.Local=2;}],
    ['copy',loan,s=>{s[6].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
    ['retag',shape,s=>{early(s)[0].Adt[1]=0;}],
    ['overflow',shape,s=>{early(s)[1][0].Const.Untagged.kind.Integer.Unsigned[1]='4294967296';}],
    ['spelling',shape,s=>{early(s)[1][0].Const.Untagged.kind.Integer.Unsigned[1]='00';}],
    ['condition',shape,s=>{s[3].Switch.data.branches[0][0].Untagged.kind.Bool=true;}],
    ['callee',loan,(s,_,f)=>{s[7].Call.call.func.Regular.kind.Fun=f.def_id;}],
    ['result',shape,s=>{s[9].Assign[1].Aggregate[0].Adt[1]=1;}],
    ['transfer',shape,s=>{s[9].Assign[1].Aggregate[1][0].Move.kind.Local=5;}],
    ['destructor',shape,s=>{s[10].Drop.fn_ptr.generics.regions[0].Body=9;}],
    ['unwind',cleanup,s=>{s[7].Call.on_unwind.statements[2].kind='Return';}],
    ['release',cleanup,s=>{s[10].Drop.on_unwind.statements[0].kind.StorageDead=3;}],
    ['late',shape,s=>{s[15]='UnwindResume';}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]==='copy_or_zero');
    const r=doc.translated.type_decls[f.signature.output.Untagged.Adt.id].Ok;
    const statements=f.body.Structured.body.statements;
    const steps=statements.map(x=>x.kind);
    edit(steps,r,f);
    steps.forEach((k,i)=>{statements[i].kind=k;});
    assert.notDeepEqual(doc,load(input));
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.observations,144);
assert.equal(report.invalid,276);
assert.equal(report.guards,24);
assert.equal(report.refused.length,36);
const sourceProof=read(join(root,'proof/LiveResultInputs.lean'));
const condition='(.ok (none, some 17), 2) := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('SpuriousCopy.lean'),sourceProof.replace(condition,'(.ok (none, some 17), 3) := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'copy on unselected success');
save(file('SpuriousCopy.log'),diagnostic);
const errors=[...diagnostic.matchAll(/SpuriousCopy\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'text_result_not_copied');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Text Results',report.observations,'native pairs,',report.invalid,'invalid calls,',
  report.guards,'guard exceptions and',report.refused.length,'refusals');
