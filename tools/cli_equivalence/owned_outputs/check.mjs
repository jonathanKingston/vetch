// Public CLI and existing direct outputs must agree byte for byte.
// Keep the direct fixture-specific Lean, mutation and native suites as well.
import { llbcDecls } from '../../llbc.mjs';
import assert from 'node:assert/strict';
import {spawnSync} from 'node:child_process';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,moduleAt,pair,refusal,run,save,success}
  from '../../cli_parity/checks.mjs';

const [work,build,dir]=process.argv.slice(2).map(p=>resolve(p));
const file=name=>join(dir,name);
const old=join(work,'target-reference/debug/llbc-emit-js');
const fresh=join(build,'package/llbc-emit-js-shared');
assert.equal(hash(fresh),load(join(build,'package/package.json')).sha256);
const units={
  known_none:['absent'], moved_slots:['select'], moved_vector:['new_model'],
  vec_ctor_owned:['make_output'], vector_new:['empty_words','empty_tasks','status'],
  owned_text:['make'],
};
const contracts=new Contracts(dir);
const report={oracle:hash(old),candidate:hash(fresh),modules:{},refusals:[]};
const max=0xffffffff;
const words=[0,1,0x7fffffff,0x80000000,max-1,max];
const inputs=[false,true].flatMap(on=>words.map(n=>[on,n]));
const native=(name,args=[],input='')=>success(spawnSync(file(name),args,{encoding:'utf8',input,timeout:60000}),name);
const parse=text=>text.trimEnd().split('\n').map(line=>line==='panic'?'panic':JSON.parse(line));
const refs={
  absent:parse(native('known_none')),
  select:parse(native('moved_slots',[],inputs.map(([b,n])=>Number(b)+' '+n+'\n').join(''))),
  new_model:parse(native('moved_vector'))[0],
  make_output:parse(native('vec_ctor_owned',words.map(String))),
  make:native('owned_text'),
};
assert.equal(refs.make,'a\0"\né😀');
assert.equal(refs.select.length,inputs.length);
assert.equal(refs.make_output.length,words.length);
const invoke=(fn,...args)=>{
  try{return fn(...args)}
  catch(e) {
    assert.equal(e.constructor,Error);
    assert.equal(e.message,'Rust panic');
    return 'panic';
  }
};
function exercise(api) {
  if(api.absent) assert.deepEqual([0,max-1,max].map(n=>invoke(api.absent,n)),refs.absent);
  if(api.select) {
    assert.deepEqual(inputs.map(args=>invoke(api.select,...args)),refs.select);
    api.select(true,5).items.push(3);
    assert.deepEqual(api.select(true,5),{count:5,items:[]});
    assert.throws(()=>api.select(1,2),TypeError);
    assert.throws(()=>api.select(false,-1),RangeError);
  }
  if(api.new_model) {
    api.new_model().tasks.push({id:3});
    assert.deepEqual(api.new_model(),refs.new_model);
  }
  if(api.make_output) {
    assert.deepEqual(words.map(n=>api.make_output(n)),refs.make_output);
    const first=api.make_output(1);
    first.numbers.push(9);
    assert.deepEqual(first.owned.values,[]);
    first.owned.values.push(7);
    assert.deepEqual(api.make_output(1),refs.make_output[1]);
    assert(Object.is(api.make_output(-0).owned.tag,-0));
  }
  if(api.empty_tasks) {
    api.empty_tasks().push({title:'🐢'});
    api.empty_words().push(2);
    assert.deepEqual(api.empty_tasks(),[]);
    assert.deepEqual(api.empty_words(),[]);
    assert.equal(api.status(),7);
  }
  if(api.make) assert.equal(api.make(),refs.make);
}
function emit(bin,args,path) {
  absent(pair(path));
  const result=run(bin,args,{PATH:''});
  assert.equal(success(result,path),'');
  assert.equal(result.stderr,'');
  return artifacts(path);
}
function reject(label,source,config,why) {
  const output=file(label+'.mjs');
  absent(pair(output));
  refusal(run(fresh,[source,output,config],{PATH:''}),label,'LLBC emission failed: '+why,pair(output));
  report.refusals.push(label);
}
for (const [name,roots] of Object.entries(units)) {
  const selection=name==='owned_text'?{export_only:roots}:{};
  const owned=save(file(name+'.json'),{...selection,owned_collections:true});
  const bare=save(file(name+'-bare.json'),selection);
  const spec=save(file(name+'-unit.json'),{roots,exports:roots.map((name,i)=>({name,function:i})),
    boundary:'checked_rust_scalars'});
  for(const width of ['host','wasm32']) {
    const id=name+'-'+width;
    const source=file(id+'.llbc');
    const out=side=>file(id+'-'+side+'.mjs');
    const digest=hash(source);
    const legacy=emit(old,[source,out('old'),owned],out('old'));
    const shared=emit(fresh,[source,out('shared'),owned],out('shared'));
    emit(fresh,[source,out('again'),owned],out('again'));
    emit(join(build,'strict/scalar-unit-emit'),['llbc',source,spec,out('unit')],out('unit'));
    matchPair(out('shared'),out('unit'));
    matchPair(out('shared'),out('again'));
    contracts.compare(await contracts.surface(out('old'),roots),await contracts.surface(out('shared'),roots),
      Object.fromEntries(roots.map(n=>[n,n])));
    for(const side of ['old','shared']) exercise(await moduleAt(out(side)));
    reject(id+'-unowned',source,bare,['owned_text','vector_new'].includes(name)
      ?'unsupported shared public signature':'unsupported shared record layout');
    if(name==='vector_new') {
      const altered=load(source);
      const record=llbcDecls(altered.translated.type_decls).find(t=>t?.item_meta.is_local);
      const field=record.kind.Struct[0];
      assert.equal(field.name,'title');
      field.name='__proto__';
      reject(id+'-invalid-layout',save(file(id+'-invalid.llbc'),altered),owned,
        'unsupported record field __proto__');
    }
    if(name==='owned_text') {
      const full=save(file(id+'-full.json'),{owned_collections:true});
      reject(id+'-conditional-drop',source,full,'scalar Core refuses statement/effect');
    }
    assert.equal(hash(source),digest);
    report.modules[id]={input:digest,legacy,shared};
  }
}
// The ordinary package and the direct scalar-unit refusal above stay
// independent of the explicitly owned payload. Use the same input bytes.
const fields={native:hash(file('field_native')),pairs:{},refusals:[]};
assert.equal(native('field_native'),refs.make);
for(const width of ['host','wasm32']) {
  const source=file('owned_text-'+width+'.llbc');
  const digest=hash(source);
  for(const all of [true,false]) {
    const id='field-'+width+'-'+(all?'module':'single'),out=side=>file(id+'-'+side+'.mjs');
    const roots=all?['make','into_record']:['into_record'];
    const config=save(file(id+'.json'),{owned_collections:true,...(all?{}:{export_only:roots})});
    const legacy=emit(old,[source,out('old'),config],out('old'));
    const shared=emit(fresh,[source,out('shared'),config,'--owned-payloads'],out('shared'));
    emit(fresh,[source,out('again'),config,'--owned-payloads'],out('again'));
    matchPair(out('shared'),out('again'));
    contracts.compare(await contracts.surface(out('old'),roots),await contracts.surface(out('shared'),roots),
      Object.fromEntries(roots.map(n=>[n,n])));
    for(const side of ['old','shared']) {
      const api=await moduleAt(out(side));
      const a=api.into_record(),b=api.into_record();
      assert.deepEqual(a,{title:refs.make});
      assert.notEqual(a,b);
      a.title='changed';
      assert.deepEqual(b,{title:refs.make});
      assert.deepEqual(api.into_record(),b);
      if(all) assert.equal(api.make(),b.title);
    }
    fields.pairs[id]={digest,legacy,shared};
  }
  const shape='returned text requires one local String transfer into its field';
  const cleanup='string expression requires exact ordered conditional cleanup';
  for(const [label,why,change] of [
    ['second-use',shape,s=>{s[6].Assign[1].Aggregate[1][0]=s[5].Assign[1].Use[0];}],
    ['stale-slot',shape,s=>{s[5].Assign[0].kind.Local=1;}],
    ['fake-read',shape,s=>{s[3].Borrowck.FakeRead.kind.Local=2;}],
    ['copy-mode',shape,s=>{s[5].Assign[1].Use[1]='No';}],
    ['bad-nominal',shape,s=>{s[6].Assign[1].Aggregate[0].Adt[0].id=700;}],
    ['bad-destination',shape,s=>{s[2].Call.dest.kind.Local=2;}],
    ['new-unwind',shape,s=>{s[2].Call.on_unwind.statements=[];}],
    ['retire-owner',shape,s=>{s[10].StorageDead=2;}],
    ['wrong-drop',shape,s=>{s[7].Drop.place.kind.Local=1;}],
    ['lost-owner',shape,s=>{s[7].Drop.on_unwind.statements.shift();}],
    ['wrong-glue',cleanup,s=>{s[7].Drop.fn_ptr.kind.Fun=999;}],
    ['unbounded-region',cleanup,s=>{s[9].Drop.fn_ptr.generics.regions[0].Body=999;}],
    ['precise-drop',cleanup,s=>{s[9].Drop.kind='Precise';}],
    ['nested-glue',cleanup+' (after release of local 2)',
      s=>{s[7].Drop.on_unwind.statements[0].kind.Drop.fn_ptr.kind.Fun=999;}],
  ]) {
    const doc=load(source);
    const fn=llbcDecls(doc.translated.fun_decls).find(f=>f?.item_meta.name.Untagged.elem.Ident?.[0]==='into_record');
    const steps=fn.body.Structured.body.statements.map(s=>s.kind);
    assert.equal(steps.length,12);
    change(steps);
    const id='field-'+width+'-'+label,path=file(id+'.mjs');
    const mutated=save(file(id+'.llbc'),doc);
    absent(pair(path));
    refusal(run(fresh,[mutated,path,file('field-'+width+'-module.json'),'--owned-payloads'],{PATH:''}),
      id,'LLBC emission failed: '+why,pair(path));
    fields.refusals.push(id);
  }
  assert.equal(hash(source),digest);
}
assert.equal(Object.keys(fields.pairs).length,4);
const userDrop=file('user-drop.mjs');
absent(pair(userDrop));
refusal(run(fresh,[file('user-drop.llbc'),userDrop,file('field-host-module.json'),'--owned-payloads'],{PATH:''}),
  'user-drop','LLBC emission failed: wire release lacks a closed scalar element and no-custom-drop witness',pair(userDrop));
fields.refusals.push('user-drop');
assert.equal(fields.refusals.length,29);
contracts.check();
save(file('fields.json'),fields);
console.log('Returned text fields verified across four pairs and 29 exact refusals');
assert.equal(Object.keys(report.modules).length,12);
assert.equal(report.refusals.length,16);
save(file('report.json'),report);
console.log('Owned outputs verified across 12 public pairs and 16 exact refusals');
