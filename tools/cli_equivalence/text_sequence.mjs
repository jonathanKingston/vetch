// Compare straight-line pushes, including observable changes to the next method.
import { llbcDecls, llbcPath } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {observe} from './push_observer.mjs';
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
const forwarding=process.argv[6]==='--forward';
assert.deepEqual(process.argv.slice(6),forwarding?['--forward']:[]);
const source=forwarding?'tools/cli_equivalence/text_forward.rs':'tools/cli_equivalence/text_sequence.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native compile');
const decode=bytes=>new TextDecoder('utf-8',{fatal:true}).decode(Uint8Array.from(bytes));
const rows=success(run(file('native'),[]),'native execution').trim().split('\n')
  .map(line=>JSON.parse(line).map(items=>items.map(decode)));
assert.equal(rows.length,6);
const names=forwarding?['single','again','twice']:['pair','repeat','reordered'];
const arities=forwarding?[1,1,1]:[2,1,3];
const report={source:hash(source),reference:hash(old),reviewed:hash(app),standalone:hash(direct),
  pairs:{},observations:0,invalid:0,histories:0,cuts:0,refused:[]};

function check(name,before,after){
  const i=names.indexOf(name),n=arities[i];
  for(const row of rows){
    const args=row[0].slice(0,n);
    for(const fn of [before,after])assert.deepEqual(fn(...args),row[i+1]);
    report.observations++;
  }
  const args=rows[2][0].slice(0,n),expected=rows[2][i+1];
  for(let j=0;j<n;j++)for(const bad of [0,{},null,undefined,new String('x'),'\udfff','\ud800']){
    const input=args.with(j,bad);
    for(const fn of [before,after]){
      const original=Object.getOwnPropertyDescriptor(Array.prototype,'push');
      let reads=0,fault;
      try{
        Object.defineProperty(Array.prototype,'push',{configurable:true,get(){reads++;return original.value;}});
        fn(...input);
      }catch(e){fault=e;}
      finally{Object.defineProperty(Array.prototype,'push',original);}
      assert.equal(reads,0);
      assert(fault instanceof TypeError);
      assert.equal(fault.message,'Invalid Rust value');
    }
    report.invalid++;
  }
  if(forwarding){
    for(const fn of [before,after]){
      const original=Object.getOwnPropertyDescriptor(String.prototype,'isWellFormed');
      let count=0,answer;
      try{
        Object.defineProperty(String.prototype,'isWellFormed',{configurable:true,value(){
          count++;
          return original.value.call(this);
        }});
        answer=fn(...args);
      }finally{Object.defineProperty(String.prototype,'isWellFormed',original);}
      assert.equal(count,1);
      assert.deepEqual(answer,expected);
    }
  }
  for(const mode of ['normal','skip','replace','reenter']){
    assert.deepEqual(observe(after,args,expected,mode),observe(before,args,expected,mode));
    report.histories++;
  }
  for(let cut=0;cut<2*expected.length;cut++){
    assert.deepEqual(observe(after,args,expected,'replace',cut),observe(before,args,expected,'replace',cut));
    report.cuts++;
  }
}

for(const width of ['host','wasm32']){
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','reverse',...names]){
    const all=[...names,'keep_word'];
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
    for(const name of selected){
      if(name==='keep_word'){
        for(const n of [0,42,4294967295])for(const mod of [before,after])assert.equal(mod[name](n),n);
      }else check(name,before[name],after[name]);
    }
    report.pairs[prefix]={input:digest,reference:artifacts(path('old')),candidate:artifacts(path('reviewed'))};
  }
  const config=file(width+'-'+names[0]+'.json');
  const shape='expected a fresh returned text vector',loan='expected the original two-phase vector loan';
  const call='expected standard Vec and text operations',cleanup='expected exact text vector drop and unwind';
  const drop=(s,i,j)=>s[i].Call.on_unwind.statements[j].kind.Drop;
  const privateTarget='expected an exact private text target';
  const reborrow='expected a scoped shared str argument and its original call';
  const bad='expected a closed unary text argument';
  const forwardMutations=[
    ['relay-metadata',reborrow,(_s,_f,_g,_l,relay)=>{relay[2].Assign[1].Ref.ptr_metadata.Read.kind.Projection[0].kind.Local=2;}],
    ['relay-cleanup',bad,(_s,_f,_g,_l,relay)=>{relay[3].Call.on_unwind.statements[1].kind='Return';}],
    ['relay-cycle',privateTarget,(_s,_f,_g,_l,relay,wrapper)=>{relay[3].Call.call.func.Regular.kind.Fun=wrapper.def_id;}],
    ['recursion',privateTarget,(s,f)=>{s[3].Call.call.func.Regular.kind.Fun=f.def_id;}],
    ['public',privateTarget,(_,f,g)=>{g.item_meta.attr_info.public=true;}],
    ['mismatched-result',privateTarget,(_,f,g)=>{g.signature.output={Untagged:{Scalar:'Bool'}};}],
    ['foreign',privateTarget,(_,f,g)=>{llbcPath(g.item_meta.name)[0].Ident[0]='other_crate';}],
    ['target',privateTarget,(_,f,g)=>{g.item_meta.opacity='Opaque';}],
    ['pointer',reborrow,s=>{s[2].Assign[1].Ref.place.kind.Projection[0].kind.Local=2;}],
    ['metadata',reborrow,s=>{s[2].Assign[1].Ref.ptr_metadata.Read.kind.Projection[0].kind.Local=2;}],
    ['mut',reborrow,s=>{s[2].Assign[1].Ref.kind='Mut';}],
    ['extent',reborrow,(_,f)=>{f.body.Structured.bound_body_regions=6;}],
    ['call-region',reborrow,s=>{s[3].Call.call.func.Regular.generics.regions[0].Body=1;}],
    ['formal',reborrow,s=>{s[3].Call.call.args[0].Move.kind.Local=1;}],
    ['return-place',reborrow,s=>{s[3].Call.dest.kind.Local=1;}],
    ['resume',bad,s=>{s[3].Call.on_unwind.statements[1].kind='Return';}],
    ['unwind-id',bad,(s,f)=>{s[3].Call.on_unwind.id=f.body.Structured.body.id;}],
    ['retired',bad,s=>{s[5].StorageDead=2;}],
    ['leaf-loan',loan,(_,f,g,l)=>{l[6].Assign[1].Ref.place.kind.Local=0;}],
    ['leaf-push',call,(_,f,g,l)=>{l[12].Call.call.args[1].Move.kind.Local=1;}],
    ['leaf-cleanup',cleanup,(_,f,g,l)=>{drop(l,12,1).place.kind.Local=5;}],
    ['leaf-return',shape,(_,f,g,l)=>{l[16].Assign[1].Use[0].Move.kind.Local=5;}],
    ['leaf-copy',loan,(_,f,g,l)=>{l[9].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
  ];
  for(const [label,reason,edit] of forwarding?forwardMutations:[
    ['bound',shape,(_,f)=>{f.body.Structured.bound_body_regions--;}],
    ['binder',shape,(_,f)=>{f.generics.regions[1].index=0;}],
    ['slot',shape,(_,f)=>{f.body.Structured.locals.locals[9].ty.Untagged.Ref[0].Body=10;}],
    ['borrow',loan,s=>{s[18].Assign[1].Ref.kind='Shared';}],
    ['receiver',loan,s=>{s[18].Assign[1].Ref.place.kind.Local=0;}],
    ['copy',loan,s=>{s[21].Assign[1].Use[0].Copy[0].kind.Local=3;}],
    ['changed-type',shape,s=>{s[21].Assign[1].Use[0].Copy[0].kind.Local=1;}],
    ['stale-witness',loan,s=>{s[21].Assign[1].Use[0].Copy[1]=s[9].Assign[1].Use[0].Copy[1];}],
    ['convert',call,s=>{s[22].Call.call.args[0].Move.kind.Local=7;}],
    ['push',call,(s,f)=>{s[24].Call.call.func.Regular.kind.Fun=f.def_id;}],
    ['stale-loan',call,s=>{s[24].Call.call.args[0].Move.kind.Local=5;}],
    ['stale-item',call,s=>{s[24].Call.call.args[1].Move.kind.Local=6;}],
    ['region',call,s=>{s[24].Call.call.func.Regular.generics.regions[0].Body=24;}],
    ['convert-unwind',cleanup,s=>{drop(s,22,0).place.kind.Local=0;}],
    ['method-unwind',cleanup,s=>{drop(s,24,0).place.kind.Local=6;}],
    ['term',cleanup,s=>{drop(s,24,1).on_unwind.statements[2].kind.UnwindTerminate[1].id=9999;}],
    ['nested',cleanup,s=>{drop(s,24,1).on_unwind.statements[0].kind.StorageDead=1;}],
    ['result',shape,s=>{s[28].Assign[1].Use[0].Move.kind.Local=10;}],
    ['drop',cleanup,s=>{s[29].Drop.fn_ptr.generics.regions[0].Body=34;}],
    ['tail',shape,s=>{s[31].StorageDead=1;}],
  ]){
    const doc=load(input);
    const local=name=>llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name&&d.item_meta.is_local);
    const f=local(names[0]),leaf=forwarding?local('pack'):undefined;
    const wrapper=forwarding?local('relay'):undefined;
    const kinds=d=>d?.body.Structured.body.statements.map(x=>x.kind);
    edit(kinds(f),f,leaf,kinds(leaf),kinds(wrapper),wrapper);
    assert.notDeepEqual(doc,load(input));
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(app,[save(file(id+'.llbc'),doc),js,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.observations,108);
assert.equal(report.invalid,forwarding?126:252);
assert.equal(report.histories,72);
assert.equal(report.cuts,forwarding?48:96);
assert.equal(report.refused.length,forwarding?46:40);
const sourceProof=read(join(root,'proof/FreshTextVector.lean'));
const condition=forwarding?'= (.ok 2,3) := by rfl':'= (.error 1,2) := by rfl';
assert.equal(sourceProof.split(condition).length,2);
const wrong=save(file('StaleLookup.lean'),sourceProof.replace(condition,forwarding?'= (.ok 3,4) := by rfl':'= (.ok 7,3) := by rfl'));
const checked=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,wrong]);
const diagnostic=requireKernelFalseClaim(checked,forwarding?'extra guard before private call':'stale lookup after push');
save(file('StaleLookup.log'),diagnostic);
const errors=[...diagnostic.matchAll(/StaleLookup\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
const pos=read(wrong).split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...pos.matchAll(/^theorem (\w+)/gm)].at(-1)[1],forwarding?'forwarded_counter':'changed_method');
assert.match(errors[0][2],/Tactic .rfl. failed/);
save(file('report.json'),report);
console.log(forwarding?'Forwarded vectors':'Borrowed sequences',report.observations,'native pairs,',report.invalid,'invalid calls,',
  report.histories,'receiver histories,',report.cuts,'throw prefixes and',report.refused.length,'refusals');
