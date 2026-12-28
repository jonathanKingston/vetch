// Live signed Results, fresh pinned extractions, independent production oracle.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {requireKernelFalseClaim} from '../lean_rejection.mjs';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-standalone');
const strict=join(build,'package/llbc-emit-js-shared');
assert.equal(hash(app),load(join(build,'package/package.json')).standalone);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/signed_results.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,32);
const report={oracle:hash(old),candidate:hash(app),source:hash(source),pairs:{},native:0,histories:0,cuts:0,refused:[]};
const names=['signed','negative','both','fallback'];
const invalid={name:'TypeError',message:'Invalid Rust value'};
const reviewed=join(build,'package/llbc-emit-js-reviewed');
assert.equal(hash(reviewed),load(join(build,'package/package.json')).reviewed);
const field=(name,tag)=>name==='negative'&&tag==='ok'||name==='fallback'&&tag==='err'?'bool':
  name==='signed'&&tag==='err'?'word':'signed';
const value=(ty,x)=>ty==='bool'?true:ty==='word'?7:x;
const used=(name,tag)=>name==='both'||tag===(name==='negative'?'err':'ok');
function check(api,name){
  const fn=api[name];
  for(const [x,y,...expected] of rows) {
    let i=names.indexOf(name)*2;
    for(const tag of ['ok','err']){
      const obj=Object.freeze({[tag]:value(field(name,tag),x)});
      assert.equal(fn(obj,...(name==='fallback'?[y]:[])),expected[i++]);
    }
  }
  for(const bad of [null,[],{},Object.create({ok:1}),{ok:1,err:1},{other:true}])
    assert.throws(()=>fn(bad,0),invalid);
  for(const tag of ['ok','err']){
    if(field(name,tag)!=='signed')continue;
    for(const x of [true,false,null,undefined,2**31,-2147483649,1n,NaN,Infinity,-0,1.5]){
      assert.throws(()=>fn({[tag]:x},0),invalid);
      if(name==='fallback')assert.throws(()=>fn({ok:3},x),{name:'RangeError',message:'Expected a Rust i32'});
    }
  }
}
function history(api,name,tag,flip,cut){
  const trace=[],fault={};
  let active=tag,reads=0;
  const count={signed:4,word:3,bool:1}[field(name,tag)];
  function step(...site){trace.push(site);if(trace.length===cut)throw fault;}
  const target={[tag]:true};
  const p=new Proxy(target,{
    ownKeys(t){step('keys');return Reflect.ownKeys(t);},
    getOwnPropertyDescriptor(t,k){step('own',k);return Reflect.getOwnPropertyDescriptor(t,k);},
    get(t,k){
      step('read',k);
      assert.equal(k,active);
      const val=value(field(name,k),-20+reads++);
      if(flip&&reads===count){delete t[k];active=k==='ok'?'err':'ok';t[active]=true;}
      return val;
    }
  });
  let result;
  try{result=api[name](p,-23);}catch(e){assert.equal(e,fault);result='injected';}
  if(cut)assert.equal(result,'injected');
  else assert.equal(reads,count+Number(used(name,active)));
  return {result,trace,active};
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
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
    '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
    ...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all',...names]) {
    const id=width+'-'+selection, selected=selection==='all'?names:[selection];
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
    const path=s=>file(id+'-'+s+'.mjs');
    const legacy=emit(old,input,config,path('old'));
    const shared=emit(app,input,config,path('shared'));
    emit(app,input,config,path('repeat'));
    emit(reviewed,input,config,path('reviewed'));
    matchPair(path('shared'),path('reviewed'));
    matchPair(path('shared'),path('repeat'));
    contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
      Object.fromEntries(selected.map(n=>[n,n])));
    const left=await moduleAt(path('old')),right=await moduleAt(path('shared'));
    for(const name of selected) {
      check(left,name);check(right,name);
      report.native+=2*rows.length;
      for(const tag of ['ok','err']) for(const flip of [false,true]) {
        const expected=history(left,name,tag,flip);
        assert.deepEqual(history(right,name,tag,flip),expected);
        report.histories++;
        for(let i=1;i<=expected.trace.length;i++) {
          assert.deepEqual(history(right,name,tag,flip,i),history(left,name,tag,flip,i));
          report.cuts++;
        }
      }
    }
    report.pairs[id]={input:digest,legacy,shared};
    for(const mode of ['ordinary','live','owned']) reject(id+'-'+mode,input,config,
      mode==='ordinary'?'record frontend refuses references or unsupported projections':
        'payload function '+(20+names.indexOf(selected[0]))+': unsupported payload type',strict,mode==='ordinary'?[]:['--'+mode+'-payloads']);
  }
  const before=await moduleAt(file(width+'-all-old.mjs')),after=await moduleAt(file(width+'-all-shared.mjs'));
  const late=()=>{let n=0;return {get ok(){return ++n===5?-0:17;}};};
  assert(Object.is(before.signed(late()),-0));
  assert.throws(()=>after.signed(late()),invalid);
  const literal=s=>s[1].Switch.branches[1].statements[0].kind.Assign[1].Use[0].Const.Untagged.kind.Integer.Signed;
  const schema='invalid standard Result declaration';
  const tag='Result input 20: wrong, duplicate or mistyped payload discriminant';
  for(const [label,reason,change] of [
    ['range','Result input 20: invalid i32 literal',(_,s)=>{literal(s)[1]='-2147483649';}],
    ['spelling','Result input 20: mistyped or noncanonical i32 literal',(_,s)=>{literal(s)[1]='-0';}],
    ['foreign',schema,t=>{t.item_meta.is_local=true;}],
    ['variant',schema,t=>{t.kind.Enum[0].name='Other';}],
    ['payload',schema,t=>{t.kind.Enum[0].fields[0].ty.Untagged.TypeVar.Free=1;}],
    ['tag',tag,(_,s)=>{s[1].Switch.data.branches[1][0].Untagged.kind.Discriminant[1]=0;}],
    ['type',tag,(_,s)=>{s[1].Switch.data.branches[0][0].Untagged.kind.Discriminant[0].id=999;}],
    ['copy','Result input 20: payload Copy witness mismatch',(_,s)=>{s[3].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=999;}],
    ['branch','Result input 20: Result projection outside selected arm',(_,s)=>{s[3].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[0]=1;}],
    ['field','Result input 20: expected product for payload field',(_,s)=>{s[3].Assign[1].Use[0].Copy[0].kind.Projection[1].Field[1]=1;}],
    ['unknown','Result input 20: unknown or unselected payload branch',(_,s)=>{s[1].Switch.data.branches[1][1]=9;}],
  ]) {
    const doc=load(input),d=doc.translated.fun_decls[20].Ok;
    const type=doc.translated.type_decls[d.signature.inputs[0].Untagged.Adt.id].Ok;
    change(type,d.body.Structured.body.statements.map(x=>x.kind));
    const id=width+'-bad-'+label;
    reject(id,save(file(id+'.llbc'),doc),file(width+'-signed.json'),reason);
  }
  assert.equal(hash(input),digest);
}
contracts.check();
const model=read(join(root,'proof/LiveResultInputs.lean'));
const step='4 0 = (.ok (), 4)';
assert.equal(model.split(step).length,2);
const changed=save(file('Stale.lean'),model.replace(step,'4 0 = (.ok (), 3)'));
const log=requireKernelFalseClaim(run('lean',['-j1','-M2048','-DElab.async=false',
  '-DwarningAsError=true','--root='+out,changed]),'missing signed guard read');
save(file('Stale.log'),log);
const errors=[...log.matchAll(/Stale\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert.match(errors[0][2],/Tactic .rfl. failed/);
const prefix=model.split('\n').slice(0,Number(errors[0][1])).join('\n');
assert.equal([...prefix.matchAll(/^theorem (\w+)/gm)].at(-1)[1],'signed_guard_trace');
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,52);
assert.equal(report.native,1024);
assert.equal(report.histories,64);
assert.equal(report.cuts,528);
save(file('report.json'),report);
console.log('Signed Result inputs',report.native,'native comparisons,',report.histories,
  'histories,',report.cuts,'exception cuts,',report.refused.length,'refusals');
