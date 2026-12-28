// Live scalar Results, fresh pinned extractions, independent production oracle.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireLeanRejection} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-reviewed');
const direct=join(build,'package/llbc-emit-js-standalone');
assert.equal(hash(app),load(join(build,'package/package.json')).reviewed);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/unit_results.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,24);
const report={oracle:hash(old),candidate:hash(app),source:hash(source),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const inputs=['check','recover','flag','select'];
const outputs=['make','invert','mark'];
const invalid={name:'TypeError',message:'Invalid Rust value'};
const panic={name:'Error',message:'Rust panic'};
function test(fn,name) {
  for(const [v,k,b,yes,no,ok,other,sum,fallback,first,second,made,inverted,marked] of rows) {
    switch(name) {
      case 'check':
        assert.equal(fn({ok:undefined}),yes);
        assert.equal(fn({err:v}),no);
        break;
      case 'recover':
        assert.equal(fn({ok:undefined},b),ok);
        assert.equal(fn({err:!b},b),other);
        break;
      case 'flag':
        if(sum===null) assert.throws(()=>fn({ok:v},k),panic);
        else assert.equal(fn({ok:v},k),sum);
        assert.equal(fn({err:b},k),fallback);
        break;
      case 'select':
        assert.equal(fn({ok:undefined},v,k),first);
        assert.equal(fn({err:b},v,k),second);
        break;
      // Deep equality checks own enumerable keys, including undefined.
      case 'make': assert.deepEqual(fn(b),made===null?{ok:undefined}:{err:made});break;
      case 'invert': assert.deepEqual(fn(b),inverted===null?{err:undefined}:{ok:inverted});break;
      case 'mark': assert.deepEqual(fn(b),marked?{ok:undefined}:{err:undefined});break;
      default: assert.fail(name);
    }
  }
  if(outputs.includes(name)) {
    for(const bad of [0,1,null,undefined,'false',new Boolean(false)])
      assert.throws(()=>fn(bad),{name:'TypeError',message:'Expected a Rust bool'});
    assert.notEqual(fn(true),fn(true));
    return;
  }
  for(const bad of [null,[],{},Object.create({ok:undefined}),{ok:undefined,err:undefined},
      {ok:null},{err:null},{ok:1n},{err:[]},{other:true}])
    assert.throws(()=>fn(bad,0,1),invalid);
  if(name==='select') {
    assert(Object.is(fn({ok:undefined},-0,3),-0));
    assert(Object.is(fn({err:false},3,-0),-0));
  }
}
function history(fn,name,tag,mode,cut) {
  const trace=[],fault={};
  function note(...x){trace.push(x);if(trace.length===cut) throw fault;}
  const value={check:[undefined,17],recover:[undefined,true],flag:[13,false],select:[undefined,false]};
  let n=0;
  const receiver=new Proxy({[tag]:true},{
    ownKeys(t){note('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){note('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(_,k){
      note('get',k);
      const v=value[name][Number(k==='err')]; n++;
      if(typeof v==='number') return mode==='overflow'?0xffffffff:v+n;
      if(typeof v==='boolean') return n===1?v:!v;
      return v;
    }
  });
  const args={check:[],recover:[true],flag:[2],select:[7,9]}[name];
  if(mode==='bad') args[args.length-1]=null;
  let result;
  try {
    result=fn(receiver,...args);
  } catch(e) {
    if(e===fault) result='injected';
    else if(mode==='bad') {
      if(name==='recover') {assert.equal(e.name,'TypeError');assert.equal(e.message,'Expected a Rust bool');}
      else {assert.equal(e.name,'RangeError');assert.equal(e.message,'Expected a Rust u32');}
      result='invalid argument';
    } else {
      assert.equal(mode,'overflow');assert.equal(e.name,'Error');assert.equal(e.message,'Rust panic');
      result='overflow';
    }
  }
  if(cut!==undefined) assert.equal(result,'injected');
  else if(mode==='bad') assert.equal(result,'invalid argument');
  return {trace,result};
}
function emit(bin,input,config,js) {
  absent(pair(js));
  const p=run(bin,[input,js,config],{PATH:''});
  assert.equal(success(p,js),'');
  assert.equal(p.stderr,'');
  return artifacts(js);
}
function reject(id,input,config,reason,bin=app,flags=[]) {
  const js=file(id+'.mjs');
  absent(pair(js));
  refusal(run(bin,[input,js,config,...flags],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
  report.refused.push(id);
}

for(const width of ['host','wasm32']) {
  function extract(suffix,flags) {
    const doc=file(width+suffix+'.llbc');
    success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
      '--dest-file='+doc,'--','--crate-type=lib','--out-dir='+out,...options,...flags,
      ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
    return doc;
  }
  // The production owned ABI rejects unit errors even on an unselected
  // sibling. Extract the plain error-output module independently.
  const input=extract('-owned',[]),digest=hash(input);
  const bare=extract('',['--cfg','bare_errors']),bareDigest=hash(bare);
  const denied=extract('-denied',['--cfg','denied']);
  for(const [doc,name] of [[bare,'invert'],[denied,'denied']]) {
    const id=width+'-owned-error-'+name;
    const config=save(file(id+'.json'),{owned_collections:true,export_only:[name]});
    reject(id+'-old',doc,config,name+': unsupported owned record',old);
    reject(id+'-new',doc,config,'owned scalar Result does not admit a unit error');
  }
  for(const [kind,names,owned_collections,doc] of [
    ['inputs',inputs,true,input],['outputs',['make'],true,input],['outputs',outputs,false,bare],
  ]) {
    for(const selection of [kind,...names]) {
      const selected=selection===kind?names:[selection];
      const id=width+'-'+selection+(owned_collections?'':'-bare'),path=s=>file(id+'-'+s+'.mjs');
      const config=save(file(id+'.json'),{owned_collections,export_only:selected});
      const legacy=emit(old,doc,config,path('old'));
      const shared=emit(app,doc,config,path('shared'));
      emit(app,doc,config,path('again'));
      emit(direct,doc,config,path('direct'));
      matchPair(path('shared'),path('again'));
      matchPair(path('shared'),path('direct'));
      contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
        Object.fromEntries(selected.map(n=>[n,n])));
      const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
      for(const name of selected) {
        test(a[name],name); test(b[name],name);
        report.native+=rows.length*(kind==='inputs'?2:1);
        if(kind==='inputs') for(const tag of ['ok','err']) {
          const modes=['live'];
          if(name!=='check') modes.push('bad');
          if(name==='flag'&&tag==='ok') modes.push('overflow');
          for(const mode of modes) {
            const replay=(api,i)=>history(api[name],name,tag,mode,i);
            const seen=replay(a);
            assert.deepEqual(replay(b),seen);
            report.histories++;
            for(let i=1;i<=seen.trace.length;i++){
              assert.deepEqual(replay(b,i),replay(a,i));
              report.cuts++;
            }
          }
        }
      }
      report.pairs[id]={legacy,shared,input:hash(doc)};
    }
  }
  assert.equal(hash(bare),bareDigest);
  const schema='invalid standard Result declaration';
  const tag='Result input 20: wrong, duplicate or mistyped payload discriminant';
  for(const [name,label,reason,change] of [
    ['check','case',schema,t=>{t.kind.Enum[0].name='Other';}],
    ['check','payload',schema,t=>{t.kind.Enum[1].fields[0].ty.Untagged.TypeVar.Free=0;}],
    ['check','tag',tag,(_,s)=>{s[1].Switch.data.branches[1][0].Untagged.kind.Discriminant[1]=0;}],
    ['check','tuple','Result input 20: expected canonical unit Result payload',(_,s,d)=>{
      d.signature.inputs[0].Untagged.Adt.generics.types[0].Untagged.Adt.forged=true;
    }],
    ['flag','projection','Result input 22: Result projection outside selected arm',(_,s)=>{
      s[4].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[0]=1;
    }],
    ['flag','scalar','Result input 22: payload Copy witness mismatch',(_,s)=>{
      s[8].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;
    }],
    ['make','tag','payload function 24: invalid Result tag',(_,s)=>{s[6].Assign[1].Aggregate[0].Adt[1]=3;}],
    ['make','wrong-arm','payload function 24: Result payload type mismatch',(_,s)=>{s[6].Assign[1].Aggregate[0].Adt[1]=1;}],
    ['make','missing','payload function 24: Result constructor requires one field',(_,s)=>{s[6].Assign[1].Aggregate[1]=[];}],
  ]) {
    const doc=load(input);
    const d=llbcDecls(doc.translated.fun_decls).find(d=>d?.item_meta.name.Untagged.elem.Ident?.[0]===name);
    const type=doc.translated.type_decls[doc.translated.fun_decls[20].Ok.signature.inputs[0].Untagged.Adt.id].Ok;
    change(type,d.body.Structured.body.statements.map(x=>x.kind),d);
    const id=width+'-'+name+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-'+name+'.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveResultInputs.lean'));
const step='| .ok x => (some x, none)';
assert.equal(model.split(step).length,2);
const changed=save(file('Missing.lean'),model.replace(step,'| .ok _ => (none, none)'));
const log=requireLeanRejection(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'missing successful unit');
save(file('Missing.log'),log);
const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
// The original unit proof must still fail once. Changing the shared
// constructor also invalidates both swapped arms, the false payload
// and the checked text success.
const failures=errors.map(([,line,message])=>{
  const prefix=model.split('\n').slice(0,Number(line)).join('\n');
  const lemma=[...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1];
  if(lemma==='text_result_success')assert.equal(message,'unsolved goals');
  else assert(message.startsWith('Tactic `rfl` failed'));
  return lemma;
});
assert.deepEqual(failures,['unit_success','opposite_slots','opposite_slots','retain_false','text_result_success']);
assert.equal(report.native,1152);
assert.equal(report.refused.length,26);
assert.equal(Object.keys(report.pairs).length,22);
save(file('report.json'),report);
console.log('Unit Result arms and arguments',report.native,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception cuts,',report.refused.length,'refusals');
