// Same Charon documents, independent reference executable, no hosted authority.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';
import {requireLeanRejection} from '../lean_rejection.mjs';

const [bundle,work,build,out]=process.argv.slice(2).map(p=>resolve(p));
const old=join(work,'target-reference/debug/llbc-emit-js');
const app=join(build,'package/llbc-emit-js-standalone');
const strict=join(build,'package/llbc-emit-js-shared');
assert.equal(hash(app),load(join(build,'package/package.json')).standalone);
const file=name=>join(out,name);
mkdirSync(out);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const contracts=new Contracts(out);
const source='tools/cli_equivalence/string_arguments.rs';
const options=['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
const rows=success(run(file('native'),[]),'native').trim().split('\n').map(JSON.parse);
assert.equal(rows.length,12);
const report={source:hash(source),oracle:hash(old),candidate:hash(app),pairs:{},observations:0,invalid:0,refused:[]};
const names=['empty','own','copy'];
function emit(binary,input,config,output) {
  absent(pair(output));
  const proc=run(binary,[input,output,config],{PATH:''});
  assert.equal(success(proc,output),'');
  assert.equal(proc.stderr,'');
  return artifacts(output);
}
function reject(id,input,config,reason,bin=app) {
  const output=file(id+'.mjs');
  absent(pair(output));
  refusal(run(bin,[input,output,config],{PATH:''}),id,'LLBC emission failed: '+reason,pair(output));
  report.refused.push(id);
}
const decoder=new TextDecoder('utf8',{fatal:true});
function check(before,after,name) {
  for (const [bytes,empty] of rows) {
    const text=decoder.decode(Uint8Array.from(bytes));
    const expected=name==='empty'?empty:text;
    assert.equal(before(text),expected);
    assert.equal(after(text),expected);
    report.observations++;
  }
  // No implicit coercion even if a non-string has an isWellFormed method.
  const trap={};
  const hostile=new Proxy({},{get(){throw trap;}});
  for(const input of [null,undefined,0,false,[],{},hostile,new String('x'),'\ud800','\udc00','a\udc00x','\ud800\ud800']) {
    for(const f of [before,after]) assert.throws(()=>f(input),{name:'TypeError',message:'Invalid Rust value'});
    report.invalid++;
  }
  const original=Object.getOwnPropertyDescriptor(String.prototype,'isWellFormed');
  for(const f of [before,after]) {
    const seen=[];
    try {
      Object.defineProperty(String.prototype,'isWellFormed',{...original,value(){
        seen.push(this);
        throw trap;
      }});
      assert.throws(()=>f('probe'),error=>error===trap);
    } finally {
      Object.defineProperty(String.prototype,'isWellFormed',original);
    }
    assert.deepEqual(seen,['probe']);
  }
}
const bad='expected a closed unary text argument';
const loan='expected a scoped shared str argument and its original call';
const move='expected a String move before the generated conditional release';
for(const width of ['host','wasm32']) {
  for(const single of [false,true]) {
    const label=width+(single?'-noalloc':'');
    const input=file(label+'.llbc');
    success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
      '--dest-file='+input,'--','--crate-type=lib','--out-dir='+out,...options,
      ...(single?['--cfg','only_empty']:[]),...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),label);
    const digest=hash(input);
    if(single) assert(!llbcDecls(load(input).translated.type_decls).some(t=>t?.item_meta.lang_item==='String'));
    for(const selection of single?['empty']:['all',...names]) {
      const id=label+'-'+selection,selected=selection==='all'?names:[selection], path=side=>file(id+'-'+side+'.mjs');
      const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:selected})});
      const legacy=emit(old,input,config,path('old'));
      const shared=emit(app,input,config,path('shared'));
      emit(app,input,config,path('again'));
      matchPair(path('shared'),path('again'));
      contracts.compare(await contracts.surface(path('old'),selected),await contracts.surface(path('shared'),selected),
        Object.fromEntries(selected.map(n=>[n,n])));
      const a=await moduleAt(path('old')),b=await moduleAt(path('shared'));
      for(const name of selected) check(a[name],b[name],name);
      report.pairs[id]={input:digest,legacy,shared};
    }
    if(single) continue;
    const config=name=>file(width+'-'+name+'.json');
    for(const name of names) {
      const reason=name==='own'?'scalar Core refuses statement/effect':'unsupported or unused byte slice source region';
      reject(width+'-strict-'+name,input,config(name),reason,strict);
      const plain=save(file(width+'-plain-'+name+'.json'),{export_only:[name]});
      reject(width+'-unowned-'+name,input,plain,reason);
    }
    for(const [name,label,expected,change] of [
      ['empty','mixed',loan,(d,s)=>{s[3].StorageDead=1;}],
      ['empty','identity','str::is_empty declaration identity or signature mismatch',(d,s,t)=>{
        t.fun_decls[s[3].Call.call.func.Regular.kind.Fun].Ok.signature.is_unsafe=true;
      }],
      ['empty','lifetime',loan,d=>{d.generics.regions[0].late_bound=false;}],
      ['empty','alias',loan,(d,s)=>{s[2].Assign[1].Ref.kind='Mut';}],
      ['empty','meta',loan,(d,s)=>{s[2].Assign[1].Ref.ptr_metadata.Read.kind.Projection[0].kind.Local=2;}],
      // The forged self-call is local. The private predicate resolver
      // must reject it before resolving any standard string operation.
      ['empty','callee','expected a closed private text predicate',(d,s)=>{s[3].Call.call.func.Regular.kind.Fun=d.def_id;}],
      ['empty','scope',loan,(d,s)=>{s[3].Call.call.func.Regular.generics.regions[0].Body=7;}],
      ['copy','witness',loan,(d,s)=>{s[2].Assign[1].Use[0].Copy[1].Untagged.kind.TraitImpl.id=9999;}],
      ['copy','ref',loan,(d,s)=>{s[2].Assign[1].Use[0].Copy[0].kind.Local=0;}],
      ['copy','dest',loan,(d,s)=>{s[3].Call.dest.kind.Local=2;}],
      ['copy','unwind',bad,(d,s)=>{s[3].Call.on_unwind.statements[1].kind='Return';}],
      ['own','kind',move,(d,s)=>{s[2].Drop.kind='Unconditional';}],
      ['own','glue',move,(d,s)=>{s[2].Drop.fn_ptr.kind.Fun=d.def_id;}],
      ['own','place',move,(d,s)=>{s[2].Drop.place.kind.Local=0;}],
      ['own','stale',move,(d,s)=>{s[1].Assign[1].Use[0].Move.kind.Local=0;}],
      ['own','repeated',bad,d=>{const b=d.body.Structured.body; b.statements.splice(2,0,b.statements[1]);}],
      ['own','order',move,d=>{const s=d.body.Structured.body.statements;[s[1],s[2]]=[s[2],s[1]];}],
    ]) {
      const doc=load(input);
      const decl=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]===name);
      change(decl,decl.body.Structured.body.statements.map(s=>s.kind),doc.translated);
      const id=width+'-bad-'+label;
      reject(id,save(file(id+'.llbc'),doc),config(name),expected);
    }
    assert.equal(hash(input),digest);
  }
}
contracts.check();
const proof=read(join(root,'proof/CoreOwnedText.lean'));
const from='some (value, none)';
assert.equal(proof.split(from).length,2);
const path=save(file('Stale.lean'),proof.replace(from,'some (value, some value)'));
const result=run('lean',['-j1','-M2048','-DElab.async=false','-DwarningAsError=true','--root='+out,path]);
const log=requireLeanRejection(result,'stale moved local');
save(file('Stale.log'),log);
const errors=[...log.matchAll(/\.lean:(\d+):\d+: error(?:\([^)]*\))?: (.*)/g)];
assert.equal(errors.length,1);
assert(errors[0][2].startsWith('Tactic `rfl` failed'));
assert(log.includes('⊢ finishMove release s (some text) = (s, some text)'));
assert.equal([...proof.split('\n').slice(0,Number(errors[0][1])).join('\n').matchAll(/^theorem (\w+)/gm)].at(-1)[1],'moved_cleanup');
assert.equal(Object.keys(report.pairs).length,10);
assert.equal(report.refused.length,46);
save(file('report.json'),report);
console.log('Text arguments',report.observations,'native comparisons,',report.invalid,'invalid calls,',
  report.refused.length,'refusals and stale move rejected');
