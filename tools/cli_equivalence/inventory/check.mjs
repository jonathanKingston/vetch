// Stable public command cohorts. Regenerate Charon inputs, then check both
// compilers independently. Success here measures emission, not JS behavior.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,hash,load,pair,read,refusal,run,save,success} from '../../cli_parity/checks.mjs';

const [bundle,work,build,joined,reviewed,out]=process.argv.slice(2).map(x=>resolve(x));
const oracle=join(work,'target-reference/debug/llbc-emit-js');
const candidate=join(build,'package/llbc-emit-js-reviewed');
const charon=join(bundle,'charon');
const original=load(join(joined,'report.json'));
const actual=load(join(reviewed,'report.json'));
const reference='3769bd9cf01e5d05ab036a0cef144ded7c1ea92b';
assert.equal(original.reference,reference);
assert.equal(actual.candidate,hash(candidate));
assert.equal(load(join(build,'package/package.json')).reviewed,actual.candidate);
const cli=load(join(import.meta.dirname,'cli.json'));
const classified={};
for(const [id,row] of Object.entries(original.cases)) {
  classified[id]=original.invalidLegacy.some(x=>x.id===id)?'invalid':
    row.reference.artifacts?'accepted':'refused';
  if(classified[id]==='accepted') assert.ok(actual.paired[id],id);
  if(id==='switch-host'||id==='switch-wasm32') {
    assert.equal(classified[id],'refused');
    assert.equal(row.reference.refused,'boundary: unsupported owned value');
    const bytes=actual.currentBytes[id];
    assert.deepEqual(bytes.inputs,[row.input,row.bindings]);
    assert.equal(bytes.rejected,28);
    assert.equal(bytes.compiler,hash(join(work,'bin/llbc-emit-js')));
    assert.equal(actual.refused[id],undefined);
  } else if(classified[id]==='refused') assert.ok(actual.refused[id],id);
}
assert.deepEqual(classified,cli);
const exceptions=load(join(import.meta.dirname,'exceptions.json'));
// Ordered fingerprints cover command names, exact bindings, reference
// JavaScript and declarations or precise reference refusal diagnostics.
// Frontend locations and target-specific metadata vary across builders.
const cohorts={
  features:'dbbed8a42756d30788291040aca97caacf84f5ed828f0a57179ebc884ad1f93a',
  audit:'9dff05e37f0140ea27026f017ef61f5350b5c75176e7084a078011b31a4765c2',
  isolated:'159b6a7b7c53fcbaa88e15648da440040f5ff4d8d1d9f68defca44b70535ffb9',
  extra:'76f722acadf960d4883c5a35e7943416cb314c642f3766643371d865163a298c',
  modules:'22b30a9e9ee5d2d41fbcba914b794006515911246dfc5d65d91442c4123cf60d',
};
function config(group,mode,selected) {
  if(group==='features') {
    assert.equal(mode,'owned');
    return '{"owned_collections":true}';
  }
  const [root,policy]=mode.split('.');
  const owned=group==='modules'||(policy??root)==='owned';
  const selection=group==='modules'?selected:policy&&root!=='module'?root:undefined;
  // Preserve the original serialized key order and whitespace.
  const flag='"owned_collections": '+owned;
  const keys=[flag];
  if(selection) {
    const key='"export_only": '+JSON.stringify([selection]);
    if(group==='isolated') keys.unshift(key);
    else keys.push(key);
  }
  return '{'+keys.join(', ')+'}';
}
function emit(id,bin,llbc,bindings,js,reason) {
  absent(pair(js));
  const result=run(bin,[llbc,js,bindings],{PATH:''});
  if(reason!==null) {
    assert.ok(reason);
    refusal(result,id,'LLBC emission failed: '+reason,pair(js));
    return {reason};
  }
  assert.equal(success(result,id),'');
  assert.equal(result.stderr,'',id);
  const [code,ts]=artifacts(js);
  return {js:code.sha256,ts:ts.sha256};
}
mkdirSync(out);
const report={reference,oracle:hash(oracle),candidate:hash(candidate),charon:hash(charon),
  cli:hash(join(reviewed,'report.json')),cases:{}};
for(const [group,fingerprint] of Object.entries(cohorts)) {
  const rows=read(join(import.meta.dirname,group+'.jsonl')).trimEnd().split('\n').map(x=>JSON.parse(x));
  const history=[];
  const count={both:0,missing:0,extra:0,neither:0};
  for(const row of rows) {
    const {name,cases}=row;
    assert.match(name,/^\w+$/);
    const dir=join(out,group+'-'+name);
    mkdirSync(dir);
    const crate=group==='features'?'feature_fixture':['extra','modules'].includes(group)?'example':name;
    const src=row.original?join(work,'reference/tools',name+'.rs'):save(join(dir,'input.rs'),row.rust);
    if(row.original) assert.equal(hash(src),row.original);
    const llbc=join(dir,'input.llbc');
    success(run(charon,['rustc','--preset=aeneas','--sysroot=default','--no-dedup-serialized-ast',
      '--dest-file='+llbc,'--','--crate-name',crate,'--crate-type=lib','--out-dir',dir,
      '--edition=2024','-C','overflow-checks=on',src]),name);
    const input=hash(llbc);
    for(const [mode,selected] of cases) {
      assert.match(mode,/^\w+(?:\.(?:bare|owned))?$/);
      const id=group+'/'+name+'/'+mode;
      assert(!Object.hasOwn(report.cases,id));
      const bindings=save(join(dir,mode+'.json'),config(group,mode,selected));
      const key=hash(bindings);
      const [oldReason,newReason]=exceptions[id]??[null,null];
      delete exceptions[id];
      const check=(bin,tag,reason)=>{
        const result=emit(id,bin,llbc,bindings,join(dir,mode+'-'+tag+'.mjs'),reason);
        assert.equal(hash(bindings),key);
        assert.equal(hash(llbc),input);
        return result;
      };
      const before=check(oracle,'oracle',oldReason);
      const after=check(candidate,'candidate',newReason);
      if(after.js) assert.deepEqual(check(candidate,'repeat',null),after,id);
      history.push([id,key,before]);
      report.cases[id]={source:hash(src),input,bindings:key,reference:before,candidate:after};
      count[before.js?(after.js?'both':'missing'):(after.js?'extra':'neither')]++;
    }
  }
  save(join(out,group+'.json'),history);
  assert.equal(createHash('sha256').update(JSON.stringify(history)).digest('hex'),fingerprint,group);
  console.log('LLBC command inventory',group,count);
}
assert.deepEqual(exceptions,{});
save(join(out,'report.json'),report);
