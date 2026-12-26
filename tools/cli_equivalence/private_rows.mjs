// The original private-owner fixture. Require the whole unit and the
// public package to produce the same target, without any host authority.
import { llbcDecls } from '../llbc.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../cli_parity/checks.mjs';
const [bundle,work,build,dir] = process.argv.slice(2).map(p=>resolve(p));
const file = name=>join(dir,name);
const old = join(work,'target-reference/debug/llbc-emit-js');
const fresh = join(build,'package/llbc-emit-js-shared');
const source = 'tools/llbc_private_vector_observation_fixture.rs';
assert.equal(hash(fresh),load(join(build,'package/package.json')).sha256);
mkdirSync(dir);
copyFileSync(join(work,'inputs/scalar.mjs'),file('scalar.mjs'));
const options = ['--edition=2024','-C','overflow-checks=on'];
success(run('rustc',[...options,'--cfg','native_oracle',source,'-o',file('native')]),'native build');
success(run(file('native'),[]),'native observe(false/true)');
const contracts = new Contracts(dir);
const report = {source:hash(source),oracle:hash(old),candidate:hash(fresh),pairs:{},refused:[]};
const empty=save(file('no-hosts.json'),{imports:{},host_signatures:{}});
const names=['observe'];
const spec=save(file('unit.json'),{roots:names,exports:[{name:'observe',function:0}],boundary:'checked_rust_scalars'});
function emit(bin,args,js) {
  absent(pair(js));
  const result=run(bin,args,{PATH:''});
  assert.equal(success(result,js),'');
  assert.equal(result.stderr,'');
  return artifacts(js);
}
for (const width of ['host','wasm32']) {
  const input=file(width+'.llbc');
  success(run(join(bundle,'charon'),['rustc','--preset=aeneas','--sysroot=default',
    '--no-dedup-serialized-ast','--dest-file='+input,'--','--crate-type=lib','--out-dir='+dir,
    ...options,...(width==='host'?[]:['--target=wasm32-unknown-unknown']),source]),width);
  const digest=hash(input);
  for(const selection of ['all','observe']) {
    const id=width+'-'+selection, path=side=>file(id+'-'+side+'.mjs');
    const config=save(file(id+'.json'),{owned_collections:true,...(selection==='all'?{}:{export_only:names})});
    const legacy=emit(old,[input,path('old'),config],path('old'));
    const shared=emit(fresh,[input,path('shared'),config],path('shared'));
    emit(fresh,[input,path('repeat'),config],path('repeat'));
    emit(join(build,'strict/scalar-unit-emit'),['llbc',input,spec,path('unit')],path('unit'));
    matchPair(path('shared'),path('unit'));
    matchPair(path('shared'),path('repeat'));
    contracts.compare(await contracts.surface(path('old'),names),await contracts.surface(path('shared'),names),
      {observe:'observe'});
    for (const side of ['old','shared']) {
      const {observe}=await moduleAt(path(side));
      for(const enabled of [false,true,false]) assert.equal(observe(enabled),23);
      for(const bad of [0,1,null,{},undefined]) assert.throws(()=>observe(bad),TypeError);
    }
    report.pairs[id]={digest,legacy,shared};
  }
  const flow='private Vec product requires fresh local rows and linear transfers';
  const cleanup='private Vec product requires exact conditional releases and unwind';
  for (const [label,reason,change] of [
    ['stale-row',flow,s=>{s[30].Call.call.args[1]=s[15].Call.call.args[1];}],
    ['stale-view',flow,s=>{s[26].Call.call.args[0]=s[11].Call.call.args[0];}],
    ['copy-text',flow,s=>{const a=s[12].Assign[1].Aggregate[1];a[1]=a[0];}],
    ['stale-move',flow,s=>{s[27].Assign[1].Aggregate[1][1]=s[12].Assign[1].Aggregate[1][1];}],
    ['overlap-loan',flow,s=>{s[21].Assign[1].Ref.place.kind.Local=4;}],
    ['loan-bound',flow,s=>{s[15].Call.call.func.Regular.generics.regions[0]={Body:999};}],
    ['view-bound',flow,s=>{s[11].Call.call.func.Regular.generics.regions[0]={Body:999};}],
    ['wrong-aggregate',flow,s=>{s[12].Assign[1].Aggregate[0]=s[36].Assign[1].Aggregate[0];}],
    ['double-move',flow,s=>{s[36].Assign[1].Aggregate[1][0]=s[35].Assign[1].Use[0];}],
    ['missing-retirement',flow,s=>{s[41].StorageDead=s[42].StorageDead;}],
    ['wrong-text-glue', 'wire release requires exact generated drop instantiation',
      s=>{s[13].Drop.fn_ptr=s[39].Drop.fn_ptr;}],
    ['wrong-order',flow,s=>{const a=s[15].Call.on_unwind.statements;[a[0],a[1]]=[a[1],a[0]];}],
    ['missing-owner',cleanup,s=>{s[11].Call.on_unwind.statements.shift();}],
    ['transfer-unwind',cleanup,s=>{s[37].Drop.on_unwind.statements.shift();}],
    ['return-drop',cleanup,s=>{s[39].Drop.on_unwind.statements.pop();}],
    ['new-unwind',cleanup,s=>{s[2].Call.on_unwind.statements[0].kind.StorageDead=1;}],
    ['nested-dead',cleanup,s=>{s[15].Call.on_unwind.statements[0].kind.Drop.on_unwind.statements[0].kind.StorageDead=1;}],
  ]) {
    const doc=load(input);
    const decl=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='make_page');
    const s=decl.body.Structured.body.statements.map(step=>step.kind);
    assert.equal(s.length,44);
    change(s);
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    const mutated=save(file(id+'.llbc'),doc);
    refusal(run(fresh,[mutated,js,file(width+'-all.json')],{PATH:''}),id,'LLBC emission failed: '+reason,pair(js));
    report.refused.push(id);
  }
  const exposed=load(input);
  const meta=llbcDecls(exposed.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='make_page').item_meta;
  Object.assign(meta.attr_info,{public:true,exported:true});
  for(const [label,llbc,flags,why] of [
    ['wire',input,['--host-bindings',empty,'--wire-views'],'call destination requires scalar/unit local'],
    ['public',save(file(width+'-exposed.llbc'),exposed),[],'storage plan requires u32/bool/unit or flat records'],
  ]) {
    const id=width+'-'+label,js=file(id+'.mjs');
    absent(pair(js));
    refusal(run(join(build,'strict/scalar-unit-emit'),['llbc',llbc,spec,js,...flags],{PATH:''}),
      id,'scalar unit refused: '+why,pair(js));
    report.refused.push(id);
  }
  // Change the final row only. The last observation must come from
  // the new item on both paths, even when the helper supplies its id.
  const changed=load(input);
  const body=llbcDecls(changed.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='make_page').body.Structured.body;
  const value=body.statements[27].kind.Assign[1].Aggregate[1][0].Const.Untagged.kind.Integer.Unsigned;
  assert.deepEqual(value,['U32','23']);
  value[1]='4294967295';
  const different=save(file(width+'-last.llbc'),changed);
  for (const [label,bin] of [['old',old],['shared',fresh]]) {
    const js=file(width+'-last-'+label+'.mjs');
    emit(bin,[different,js,file(width+'-all.json')],js);
    const api=await moduleAt(js);
    for(const enabled of [false,true]) assert.equal(api.observe(enabled),4294967295);
  }
  assert.equal(hash(input),digest);
}
assert.equal(Object.keys(report.pairs).length,4);
assert.equal(report.refused.length,38);
contracts.check();
save(file('report.json'),report);
console.log('Private vector observations',Object.keys(report.pairs).length,'pairs and',report.refused.length,'exact refusals');
