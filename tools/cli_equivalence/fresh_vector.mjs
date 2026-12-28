// Check fresh text vectors using native Rust and the frozen CLI.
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
const owned=process.argv[6]==='--owned';
assert.deepEqual(process.argv.slice(6),owned?['--owned']:[]);
const source=owned?'tools/cli_equivalence/owned_text_vector.rs':'tools/cli_equivalence/fresh_vector.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,8);
const names=owned?['empty_words','move_word']:['collect_word'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,refused:[]};
const decode=bytes=>new TextDecoder('utf-8',{fatal:true}).decode(Uint8Array.from(bytes));
function observe(fn,mode){
  const original=Object.getOwnPropertyDescriptor(Array.prototype,'push');
  const token={};
  let reads=0,calls=0,receiver,invoked,value,argument,fault,nested;
  try{
    Object.defineProperty(Array.prototype,'push',{
      configurable:true,get(){
        reads++;
        receiver=this;
        if(mode==='lookup')throw token;
        return function(item){
          calls++;
          invoked=this;
          argument=item;
          if(mode==='reenter'){
            Object.defineProperty(Array.prototype,'push',original);
            nested=fn('inside');
          }
          if(mode!=='skip')original.value.call(this,item);
          if(mode==='extra')this[1]='also written';
          if(mode==='throw')throw token;
          return ['irrelevant'];
        };
      }
    });
    value=fn('a🌳');
  }catch(error){fault=error;}
  finally{Object.defineProperty(Array.prototype,'push',original);}
  assert.equal(reads,1);
  assert.equal(calls,mode==='lookup'?0:1);
  assert(Array.isArray(receiver));
  if(calls){
    assert.equal(invoked,receiver);
    assert.equal(argument,'a🌳');
  }
  if(mode==='lookup'||mode==='throw')assert.equal(fault,token);
  else {
    assert.equal(fault,undefined);
    assert.equal(value,receiver);
  }
  if(mode==='reenter'){
    assert.notEqual(receiver,nested);
    assert.deepEqual(nested,['inside']);
  }
  const expected=mode==='skip'||mode==='lookup'?[]:mode==='extra'?['a🌳','also written']:['a🌳'];
  assert.deepEqual(receiver,expected);
  return {reads,calls,receiver,argument,nested,threw:fault===token};
}
function check(name,before,after){
  if(name==='empty_words'){
    for(const fn of [before,after]){
      const original=Object.getOwnPropertyDescriptor(Array.prototype,'push');
      let first,second,reads=0;
      try{
        Object.defineProperty(Array.prototype,'push',{configurable:true,get(){
          reads++;
          throw new Error('empty vector touched push');
        }});
        first=fn();
        first[0]='touched';
        second=fn();
      }finally{Object.defineProperty(Array.prototype,'push',original);}
      assert.equal(reads,0);
      assert.deepEqual(first,['touched']);
      assert.deepEqual(second,[]);
      assert.notEqual(first,second);
    }
    report.empty=(report.empty??0)+1;
    return;
  }
  assert.equal(name,owned?'move_word':'collect_word');
  for(const [bytes,n,item] of rows){
    const input=decode(bytes);
    const expected=[decode(item)];
    assert.equal(n,1);
    for(const fn of [before,after]){
      const first=fn(input);
      assert.deepEqual(first,expected);
      first[0]='touched';
      const second=fn(input);
      assert.notEqual(first,second);
      assert.deepEqual(second,expected);
    }
    report.observations++;
  }
  for(const bad of [null,0,undefined,{},new String('x'),'\udfff','\ud800']){
    for(const fn of [before,after])assert.throws(()=>fn(bad),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid++;
  }
  for(const mode of ['normal','skip','extra','lookup','throw','reenter']){
    assert.deepEqual(observe(after,mode),observe(before,mode));
    report.histories++;
  }
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse',...names]) {
    const selected=selection==='all'?[...names,'keep_word']:selection==='reverse'?['keep_word',...names]:[selection];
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
  const config=file(width+'-'+(owned?'move_word':'collect_word')+'.json');
  const strict=join(build,'package/llbc-emit-js-shared');
  for(const fn of names)for(const [name,bin,policy] of [
    ['plain',direct,{export_only:[fn]}],
    ['strict',strict,{owned_collections:true,export_only:[fn]}],
  ]){
    const reason=fn==='empty_words'?'unsupported shared public signature':
      fn==='move_word'?'scalar Core refuses call unwind effects':'fresh Vec requires a scalar row with no destructor';
    const id=width+'-'+name+(owned?'-'+fn:''),js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(bin,[input,js,save(file(id+'.json'),policy)],{PATH:''}),id,
      'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  const shape='expected a fresh returned text vector',loan='expected the original two-phase vector loan';
  const call='expected standard Vec and text operations',cleanup='expected exact text vector drop and unwind';
  const release=(s,i,j)=>s[i].Call.on_unwind.statements[j].kind.Drop;
  const change=(s,i,f)=>{s[i].Call.call.func.Regular.kind.Fun=f.def_id;};
  const ownedMutations=[
    ['empty-region',shape,(_,f)=>{f.body.Structured.bound_body_regions=1;}],
    ['empty-live',shape,s=>{s[0].StorageLive=1;}],
    ['empty-call',call,(s,f)=>change(s,1,f)],
    ['empty-dest',call,s=>{s[1].Call.dest.kind.Local=1;}],
    ['empty-tail',cleanup,s=>{s[1].Call.on_unwind.statements[0].kind='Return';}],
    ['empty-return',shape,(_,f)=>{f.body.Structured.body.statements[2].kind={StorageDead:0};}],
    ['allocate',call,(s,f)=>change(s,2,f)],
    ['push',call,(s,f)=>change(s,9,f)],
    ['region',shape,(_,f)=>{f.body.Structured.bound_body_regions=10;}],
    ['loan',loan,s=>{s[6].Assign[1].Ref.place.kind.Local=0;}],
    ['shared',loan,s=>{s[6].Assign[1].Ref.kind='Shared';}],
    ['move',shape,s=>{s[8].Assign[1].Use[0].Move.kind.Local=5;}],
    ['push-item',call,s=>{s[9].Call.call.args[1].Move.kind.Local=1;}],
    ['push-region',call,s=>{s[9].Call.call.func.Regular.generics.regions[0].Body=7;}],
    ['result',shape,s=>{s[13].Assign[1].Use[0].Move.kind.Local=5;}],
    ['new-drop',cleanup,s=>{release(s,2,0).place.kind.Local=5;}],
    ['swapped',cleanup,s=>{const a=s[9].Call.on_unwind.statements;[a[0],a[2]]=[a[2],a[0]];}],
    ['double',cleanup,s=>{release(s,9,1).on_unwind.statements[1].kind.UnwindTerminate[1].id=9999;}],
    ['drop',cleanup,s=>{s[14].Drop.fn_ptr.generics.regions[0].Body=9;}],
    ['exit-tail',cleanup,s=>{s[14].Drop.on_unwind.statements[0].kind.Drop.place.kind.Local=5;}],
    ['moved',cleanup,s=>{s[16].Drop.fn_ptr.generics.regions[0].Body=2;}],
    ['tail',shape,s=>{s[17].StorageDead=2;}],
  ];
  for(const [label,reason,edit] of owned?ownedMutations:[
    ['region',shape,(_,f)=>{f.body.Structured.bound_body_regions=20;}],
    ['allocate',call,(s,f)=>change(s,2,f)],
    ['convert',call,(s,f)=>change(s,10,f)],
    ['push',call,(s,f)=>change(s,12,f)],
    ['shared',loan,s=>{s[6].Assign[1].Ref.kind='Shared';}],
    ['loan',loan,s=>{s[6].Assign[1].Ref.place.kind.Local=0;}],
    ['copy',loan,s=>{s[9].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
    ['inferred',loan,s=>{s[9].Assign[1].Use[0].Copy[1].Untagged.trait_decl_ref.generics.types[0].Untagged.Ref[0].Body=8;}],
    ['out',call,s=>{s[10].Call.dest.kind.Local=6;}],
    ['push-loan',call,s=>{s[12].Call.call.args[0].Move.kind.Local=2;}],
    ['push-item',call,s=>{s[12].Call.call.args[1].Move.kind.Local=6;}],
    ['push-region',call,s=>{s[12].Call.call.func.Regular.generics.regions[0].Body=9;}],
    ['allocator','Vec::push call instantiation mismatch',s=>{s[12].Call.call.func.Regular.generics.types.reverse();}],
    ['result',shape,s=>{s[16].Assign[1].Use[0].Move.kind.Local=5;}],
    ['new-tail',cleanup,s=>{s[2].Call.on_unwind.statements[1].kind='Return';}],
    ['converted-drop',cleanup,s=>{release(s,10,0).place.kind.Local=0;}],
    ['swapped',cleanup,s=>{const a=s[12].Call.on_unwind.statements;[a[0],a[1]]=[a[1],a[0]];}],
    ['double',cleanup,s=>{release(s,12,0).on_unwind.statements[1].kind.UnwindTerminate[1].id=9999;}],
    ['on-error',cleanup,s=>{release(s,12,1).kind='Precise';}],
    ['drop',cleanup,s=>{s[17].Drop.fn_ptr.generics.regions[0].Body=19;}],
    ['tail',shape,s=>{s[19].StorageDead=2;}],
  ]){
    const doc=load(input);
    const empty=label.startsWith('empty-');
    const name=owned?(empty?'empty_words':'move_word'):'collect_word';
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    edit(f.body.Structured.body.statements.map(x=>x.kind),f);
    assert.notDeepEqual(doc,load(input));
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,empty?file(width+'-empty_words.json'):config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
if(owned)assert.equal(report.empty,6);
assert.equal(Object.keys(report.pairs).length,owned?8:6);
assert.equal(report.observations,48);
assert.equal(report.invalid,42);
assert.equal(report.histories,36);
assert.equal(report.refused.length,owned?52:46);
const sourceProof=read(join(root,'proof/FreshTextVector.lean'));
const condition=owned?'= (.ok 8, 9) := by rfl':'(.error 19, 2) := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('LostMutation.lean'),sourceProof.replace(condition,owned?'= (.ok 8, 8) := by rfl':'(.error 19, 1) := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'lost mutation before throw');
save(file('LostMutation.log'),diagnostic);
const errors=[...diagnostic.matchAll(/LostMutation\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],owned?'advances_freshness':'changed_before_throw');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Fresh vectors',report.observations,'native pairs,',report.invalid,'invalid calls,',
  report.histories,'receiver histories and',report.refused.length,'refusals');
