// Original compiler, native Rust, and the opt-in ignored text Result.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
mkdirSync(out);
const file=n=>join(out,n),bin=n=>join(build,'package/llbc-emit-js-'+n);
const old=join(work,'target-reference/debug/llbc-emit-js');
const direct=bin('standalone'),app=bin('reviewed');
const info=load(join(build,'package/package.json'));
assert.equal(hash(direct),info.standalone);
assert.equal(hash(app),info.reviewed);
const source='tools/cli_equivalence/result_text_input.rs';
const flags=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...flags,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native oracle').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,25);
const texts=['','a','🦀','e\u0301','\0'];
const names=['present','missing'];
const contracts=new Contracts(out);
const report={source:hash(source),reference:hash(old),package:hash(app),pairs:{},native:0,invalid:0,
  histories:0,cuts:0,strict:0,refused:[]};
const invalid={name:'TypeError',message:'Invalid Rust value'};

// Reobserve the tag independently of the guard. No body read for a
// wildcard, even if the initial tag was on the opposite arm.
function trace(fn,first,text,flip,cut=0){
  const string=first?'ok':'err',word=first?'err':'ok',key=text?string:word;
  const log=[],token={};
  const step=k=>{log.push(k);if(log.length===cut)throw token;};
  let dispatch=false,checks=0;
  const arg=new Proxy({[key]:true},{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){
      step('own '+k);
      if(k==='ok'&&++checks===(key==='ok'?3:2))dispatch=true;
      if(dispatch&&flip)return k===key?undefined:{value:true,configurable:true,enumerable:true};
      return Reflect.getOwnPropertyDescriptor(t,k);
    },
    get(t,k){
      step((dispatch?'body ':'guard ')+k);
      if(k===string)return '🦀';
      if(dispatch){
        assert.equal(fn({[string]:'nested'}),first?1:42);
        step('nested');
      }
      return dispatch?103:9;
    },
  });
  try{
    const value=fn(arg);
    assert.equal(cut,0);
    const ignored=text!==flip;
    assert.equal(value,ignored?(first?1:42):103);
    assert(!log.includes('body '+string));
    assert.equal(log.filter(s=>s==='body '+word).length,ignored?0:1);
    assert.equal(log.filter(s=>s==='guard '+key).length,text?1:3);
    return {value,log};
  }catch(e){
    assert(cut);
    assert.equal(e,token);
    return {log,failed:true};
  }
}
function check(name,before,after){
  const first=name==='present',string=first?'ok':'err',word=first?'err':'ok';
  for(const [i,[n,a,b,c,d]] of rows.entries()){
    const t=texts[i%texts.length];
    for(const fn of [before,after]){
      assert.equal(fn(Object.freeze({ok:first?t:n})),first?a:c);
      assert.equal(fn(Object.freeze({err:first?n:t})),first?b:d);
    }
    report.native++;
  }
  for(const bad of [null,[],{},{ok:'',err:0},{[string]:null},{[string]:1},
    {[string]:'\ud800'},{[string]:'\udfff'},{[word]:-1},{[word]:2**32},{[word]:NaN}]){
    for(const fn of [before,after])assert.throws(()=>fn(bad),invalid);
    report.invalid++;
  }
  const late=()=>{let n=0;return {get [word](){return ++n===4?-1:17;}};};
  assert.equal(before(late()),-1);
  assert.throws(()=>after(late()),invalid);
  report.strict++;
  for(const text of [true,false])for(const flip of [false,true]){
    const expected=trace(before,first,text,flip);
    assert.deepEqual(trace(after,first,text,flip),expected);
    report.histories++;
    for(let n=1;n<=expected.log.length;n++){
      const prefix=trace(before,first,text,flip,n);
      assert.deepEqual(prefix.log,expected.log.slice(0,n));
      assert.deepEqual(trace(after,first,text,flip,n),prefix);
      report.cuts++;
    }
  }
}

for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...flags,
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
  const config=file(width+'-present.json');
  for(const [name,compiler,spec,error] of [
    ['plain',direct,{export_only:['present']},'payload function 20: payload requires transparent local nominal identity'],
    ['strict',bin('shared'),load(config),'missing standard String drop glue'],
  ]){
    const id=width+'-'+name,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(compiler,[input,js,save(file(id+'.json'),spec)],{PATH:''}),id,'LLBC emission failed: '+error,pair(js));
    report.refused.push(id);
  }
  const reason='Result input 20: expected the closed text Result receiver and conditional release';
  const tag='Result input 20: wrong, duplicate or mistyped payload discriminant';
  const glue='Result input 20: invalid generated Destruct metadata join';
  for(const [label,expected,edit] of [
    ['receiver',reason,({drop})=>{drop.place.kind.Local=0;}],
    ['drop-kind',reason,({drop})=>{drop.kind='Unconditional';}],
    ['target',reason,({drop})=>{drop.fn_ptr.kind.Fun=20;}],
    ['arguments',reason,({drop})=>{drop.fn_ptr.generics.types.reverse();}],
    ['region',reason,({drop})=>{drop.fn_ptr.generics.regions[0].Body=1;}],
    ['unwind',reason,({drop})=>{drop.on_unwind.statements[1].kind='Return';}],
    ['unwind-slot',reason,({drop})=>{drop.on_unwind.statements[0].kind.StorageDead=0;}],
    ['skip',reason,({steps})=>{steps.splice(2,1);}],
    ['twice',reason,({steps})=>{steps.splice(2,0,steps[2]);}],
    ['early',reason,({branches})=>{branches[0].statements.push({kind:'Return'});}],
    ['live',reason,({steps})=>{steps[3].kind.StorageDead=0;}],
    ['string','Result input 20: expected a closed unary text argument',({text})=>{text.item_meta.is_local=true;}],
    ['nominal','invalid standard Result declaration',({result})=>{result.kind.Enum[0].name='Other';}],
    ['opaque',glue,({destructor})=>{destructor.body='Missing';}],
    ['unsafe',glue,({destructor})=>{destructor.signature.is_unsafe=false;}],
    ['foreign','standalone input cannot carry host authority',({destructor})=>{destructor.item_meta.is_extern=true;}],
    ['tag',tag,({sw})=>{sw.data.branches[1][0].Untagged.kind.Discriminant[1]=0;}],
    ['copy','Result input 20: payload Copy witness mismatch',({copy})=>{copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['wrong-arm','Result input 20: Result projection outside selected arm',({copy})=>{copy[0].kind.Projection[1].Field[0]=0;}],
  ]) {
    const doc=load(input),t=doc.translated,d=t.fun_decls[20].Ok;
    const a=d.signature.inputs[0].Untagged.Adt;
    const result=t.type_decls[a.id].Ok,text=t.type_decls[a.generics.types[0].Untagged.Adt.id].Ok;
    const steps=d.body.Structured.body.statements,sw=steps[1].kind.Switch,branches=sw.branches;
    const copy=branches[1].statements[1].kind.Assign[1].Use[0].Copy;
    const drop=steps[2].kind.Drop,destructor=t.fun_decls[drop.fn_ptr.kind.Fun].Ok;
    edit({steps,sw,branches,copy,drop,destructor,result,text});
    assert.notDeepEqual(doc,load(input),label);
    const id=width+'-bad-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+expected,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,8);
assert.equal(report.native,300);
assert.equal(report.invalid,132);
assert.equal(report.histories,48);
assert.equal(report.strict,12);
assert.equal(report.refused.length,42);
assert.equal(report.cuts,360);
const model=read(join(root,'proof/LiveResultInputs.lean'));
const claim='(.ok 23, 2) := by rfl';
assert.equal(model.split(claim).length,2);
const wrong=save(file('ExtraRead.lean'),model.replace(claim,'(.ok 23, 3) := by rfl'));
const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const log=requireKernelFalseClaim(result,'extra wildcard read');
save(file('ExtraRead.log'),log);
const errors=[...log.matchAll(/ExtraRead\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'wildcard_trace');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Result text receivers',report.native,'native pairs,',report.histories,'histories,',report.cuts,
  'exception prefixes,',report.invalid,'invalid,',report.strict,'late checks and',report.refused.length,'LLBC refusals');
