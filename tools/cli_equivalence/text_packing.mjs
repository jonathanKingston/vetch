// Check moved text Result and borrowed text Option using native Rust and the frozen CLI.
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
const source='tools/cli_equivalence/text_packing.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const rows=success(run(file('native'),[]),'native execution').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,16);
const names=['owned','owned_reverse','borrowed','borrowed_reverse'];
const layouts=['sb','bs','sb','bs'];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,throws:0,refused:[]};
const guards={
  s:{name:'TypeError',message:'Invalid Rust value'},
  b:{name:'TypeError',message:'Expected a Rust bool'},
  n:{name:'RangeError',message:'Expected a Rust u32'},
};
const decode=x=>new TextDecoder('utf-8',{fatal:true}).decode(Uint8Array.from(x));
function check(name,before,after){
  const idx=names.indexOf(name),order=layouts[idx];
  const args=(s,b)=>Array.from(order,k=>({s,b})[k]);
  for(const [bytes,b,...results] of rows){
    const raw=results[idx];
    const target=raw===null?null:'err' in raw?raw:'ok' in raw?{ok:decode(raw.ok)}:{value:decode(raw.value)};
    for(const fn of [before,after]){
      const input=args(decode(bytes),b);
      const first=fn(...input);
      assert.deepEqual(first,target);
      if(first!==null){
        first.changed=true;
        const second=fn(...input);
        assert.notEqual(first,second);
        assert.deepEqual(second,target);
      }
    }
    report.observations++;
  }
  for(const values of [[null,null],['a',0],[true,true],[{},true],[undefined,false],['\udfff',false],['\ud800',true],[new String('x'),false]]){
    const input=args(...values);
    const first=order==='bs'&&typeof values[1]!=='boolean'?'b':
      typeof values[0]!=='string'||!values[0].isWellFormed()?'s':'b';
    for(const fn of [before,after])assert.throws(()=>fn(...input),guards[first]);
    report.invalid++;
  }
  for(const b of [true,false]){
    for(const fn of [before,after]){
      const original=Object.getOwnPropertyDescriptor(String.prototype,'isWellFormed'),token={};
      let reads=0,fault;
      try{
        Object.defineProperty(String.prototype,'isWellFormed',{configurable:true,value(){reads++;throw token;}});
        fn(...args('x',b));
      }catch(e){fault=e;}
      finally{Object.defineProperty(String.prototype,'isWellFormed',original);}
      assert.equal(fault,token);
      assert.equal(reads,1);
    }
    report.throws++;
  }
}
for(const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse',...names]) {
    const all=[...names,'number'];
    const selected=selection==='all'?all:selection==='reverse'?all.toReversed():[selection];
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
      if(name==='number')for(const mod of [before,after])assert.equal(mod.number(7),7);
      else check(name,before[name],after[name]);
    }
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  const owned='expected a conditional owned String transfer',drop='invalid conditional String cleanup';
  const shape='expected an exact conditional text Result',exit='expected exact text Result cleanup';
  const loan='expected a checked String conversion loan';
  const edge=(s,n)=>s[3].Switch.branches[n].statements.map(t=>t.kind);
  for(const [name,tag,reason,edit] of [
    ['owned','move',owned,s=>{edge(s,0)[1].Assign[1].Use[0].Move.kind.Local=4;}],
    ['owned','tag',owned,s=>{edge(s,0)[2].Assign[1].Aggregate[0].Adt[1]=1;}],
    ['owned','error',owned,s=>{edge(s,1)[0].Assign[1].Aggregate[0].Adt[1]=0;}],
    ['owned','literal',owned,s=>{edge(s,1)[0].Assign[1].Aggregate[1][0].Const.Untagged.kind.Integer.Unsigned[1]='09';}],
    ['owned','drop',drop,s=>{edge(s,0)[3].Drop.place.kind.Local=1;}],
    ['owned','cleanup',drop,s=>{edge(s,0)[3].Drop.on_unwind.statements[0].kind.Drop.place.kind.Local=4;}],
    ['owned_reverse','invert',owned,s=>{s[3].Switch.data.fallback=1;}],
    ['owned_reverse','late',drop,s=>{s[5].Drop.fn_ptr.generics.regions[0].Body=2;}],
    ['owned_reverse','owner',owned,s=>{edge(s,1)[1].Assign[1].Use[0].Move.kind.Local=1;}],
    ['owned_reverse','resume',drop,s=>{s[5].Drop.on_unwind.statements[2].kind='Return';}],
    ['borrowed','copy',loan,s=>{s[6].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
    ['borrowed','loan',shape,s=>{s[6].Assign[1].Use[0].Copy[0].kind.Local=5;}],
    ['borrowed','some',shape,s=>{s[9].Assign[1].Aggregate[0].Adt[1]=0;}],
    ['borrowed','none',shape,s=>{edge(s,1)[0].Assign[1].Aggregate[0].Adt[1]=1;}],
    ['borrowed','copy-resume',exit,s=>{s[7].Call.on_unwind.statements[2].kind='Return';}],
    ['borrowed','drop-resume',exit,s=>{s[10].Drop.on_unwind.statements[0].kind.StorageDead=1;}],
    ['borrowed_reverse','condition',shape,s=>{s[2].Assign[1].Use[0].Copy[0].kind.Local=2;}],
    ['borrowed_reverse','reversed-none',shape,s=>{s[4].Assign[1].Aggregate[0].Adt[1]=1;}],
    ['borrowed_reverse','reversed-some',shape,s=>{edge(s,1)[5].Assign[1].Aggregate[1][0].Move.kind.Local=5;}],
    ['borrowed_reverse','after',shape,s=>{edge(s,1)[10].StorageDead=2;}],
  ]){
    const doc=load(input);
    const f=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name&&d.item_meta.is_local);
    edit(f.body.Structured.body.statements.map(x=>x.kind));
    assert.notDeepEqual(doc,load(input));
    const id=width+'-'+tag,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,file(width+'-'+name+'.json')],{PATH:''}),id,
      'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,12);
assert.equal(report.observations,384);
assert.equal(report.invalid,192);
assert.equal(report.throws,48);
assert.equal(report.refused.length,40);
const sourceProof=read(join(root,'proof/TextResultFlow.lean'));
const condition='= (none,0,0) := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('EagerCopy.lean'),sourceProof.replace(condition,'= (none,1,0) := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,'unselected copy');
save(file('EagerCopy.log'),diagnostic);
const errors=[...diagnostic.matchAll(/EagerCopy\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'no_copy_when_absent');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log('Text ownership',report.observations,'native pairs,',report.invalid,'invalid calls,',
  report.throws,'guard throws and',report.refused.length,'refusals');
