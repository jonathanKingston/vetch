// Replay the production argv against the statically linked reviewed package.
// Reuse only input identities and independently checked pairs and refusals.
import {currentBytes} from './current_bytes.mjs';
import assert from 'node:assert/strict';
import {copyFileSync,cpSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,artifacts,Contracts,hash,load,matchPair,pair,read,refusal,root,run,save,success}
  from '../cli_parity/checks.mjs';

const [work,build,joined,standalone,out]=process.argv.slice(2).map(x=>resolve(x));
const profile=load(join(build,'package/package.json'));
const exe=join(build,'package/llbc-emit-js-reviewed');
const audit=load(join(joined,'report.json'));
const direct=load(join(standalone,'report.json'));
assert.equal(hash(exe),profile.reviewed);
assert.equal(direct.candidate,profile.standalone);
assert.deepEqual(audit.package,profile);
const result={candidate:profile.reviewed,paired:{},refused:{},currentBytes:{},controls:{},repeated:{}};
const types=new Contracts(out);
const usage='usage: llbc-emit-js-reviewed INPUT.llbc OUTPUT.mjs BINDINGS.json';
const unknown='no reviewed host authority for these bindings';
const staticText='unapproved static-text import table or source crate';
const reasons={closure:staticText,'invalid-default':usage};
for(const id of ['state-absent','state-scalar','state-missing','wrong-timer','missing-import',
  'wrong-type','wrong-dom-signature']) reasons[id]=unknown;
function expand(p) {
  assert.match(p,/^(repo|run)\//);
  return resolve(p.startsWith('repo/')?root:work,p.slice(p.indexOf('/')+1));
}
const input=id=>expand(audit.cases[id].reference.argv[0]);
const config=id=>expand(audit.cases[id].reference.argv[2]);
const file=name=>join(out,name);
const dist=file('dist');
mkdirSync(out);
mkdirSync(dist);
mkdirSync(file('browser'));
copyFileSync(join(root,'browser/host.mjs'),file('browser/host.mjs'));
cpSync(join(root,'node_modules/d3-format'),file('node_modules/d3-format'),{recursive:true});
for(const name of ['typed-host-platform.mjs','host-callbacks-platform.mjs']) {
  copyFileSync(join(work,'audit/legacy',name),join(dist,name));
}
for(const name of ['original','revised']) {
  mkdirSync(file(name));
  copyFileSync(join(work,'inputs',name,'dist/dom-checked.mjs'),file(name+'/dom-checked.mjs'));
}
copyFileSync(join(work,'audit/idl/dom-idl.mjs'),file('revised/dom-idl.mjs'));
function check(id,src,cfg,dest,reason,args=[]) {
  absent(pair(dest));
  const before=[hash(src),hash(cfg)];
  const proc=run(exe,[src,dest,cfg,...args],{PATH:''});
  assert.deepEqual([hash(src),hash(cfg)],before);
  if(reason) {
    refusal(proc,id,'LLBC emission failed: '+reason,pair(dest));
    return;
  }
  assert.deepEqual(args,[]);
  assert.equal(success(proc,id),'');
  assert.equal(proc.stderr,'');
}
for(const [id,row] of Object.entries(audit.cases)) {
  const src=input(id),cfg=config(id);
  assert.equal(hash(src),row.input);
  assert.equal(hash(cfg),row.bindings);
  const hosted=direct.deniedHosts.includes(id);
  const failed=direct.refused.includes(id);
  const expected=failed?(reasons[id]??direct.diagnostics[id]):null;
  assert.equal(Boolean(expected),Boolean(row.shared.refused||audit.sharedOnly.includes(id)),id);
  if (id==='switch-host' || id==='switch-wasm32') {
    // Keep the frozen reference and both historical shared profiles
    // pinned to their diagnostics. Independently check current admission.
    assert.equal(row.reference.refused,'boundary: unsupported owned value');
    assert.equal(row.shared.refused,'unsupported shared public signature');
    assert.equal(expected,row.shared.refused);
    assert.deepEqual(row.reference.argv.slice(3),[]);
    result.currentBytes[id]=await currentBytes(work,file(id),exe,id,src,cfg,types);
    continue;
  }
  const dest=['original','revised'].includes(id)?file(id+'/todo-dom.mjs'):join(dist,id+'.mjs');
  check(id,src,cfg,dest,expected,row.reference.argv.slice(3));
  if(failed) {
    result.refused[id]=expected;
    continue;
  }
  if(hosted) {
    assert(row.authority);
    assert.deepEqual(artifacts(dest),row.shared.artifacts,id);
    matchPair(dest,expand(row.shared.argv[1]));
  } else {
    assert(direct.paired.includes(id));
    matchPair(dest,join(standalone,id+'.mjs'));
  }
  await types.surface(dest,row.exports);
  result.paired[id]=artifacts(dest);
  if(hosted) {
    // The names and location of both inputs must be irrelevant.
    const a=file(id+'-source'),b=file(id+'-config'),repeat=file(id+'-repeat.mjs');
    copyFileSync(src,a);
    copyFileSync(cfg,b);
    check(id,a,b,repeat,null);
    matchPair(repeat,dest);
    result.repeated[id]=row.authority;
  }
}
assert.equal(Object.keys(result.paired).length,102);
assert.deepEqual(Object.keys(result.currentBytes).sort(),['switch-host','switch-wasm32']);
assert.equal(Object.keys(result.refused).length,45);
assert.equal(Object.keys(result.repeated).length,7);
assert.deepEqual(audit.invalidLegacy.map(row=>row.id).sort(),['keywords','partial']);
assert(result.paired.keywords && result.refused.partial);
types.check();
function deny(label,src,cfg,reason,args) {
  const dest=file('refuse-'+label+'.mjs');
  check(label,src,cfg,dest,reason,args);
  result.controls[label]={source:hash(src),config:hash(cfg),reason};
}
for(const [src,table,reason] of [
  ['host','typed_host-false','unauthorized host symbol'],
  ['counter','typed_host-true','unused shared rename, import or host authority'],
  ['typed_host-true','host',staticText],
  ['host_callbacks-true','typed_host-true','unauthorized host symbol'],
  ['typed_host-true','host_callbacks-true','named callbacks require the complete constructor and handle projection'],
  ['original','revised','host schema disagrees with authorized capability: dom_query'],
  ['revised','original','missing public selection'],
  ['counter','revised','unhosted external views require an empty host table'],
  ['counter','host_callbacks-true','production bindings disagree with named callback authority'],
]) deny(src+'-as-'+table,input(src),config(table),reason);
for(const id of ['host','revised','original']) {
  deny(id+'-reformatted',input(id),save(file(id+'-reformatted.json'),read(config(id))+' '),unknown);
}
for(const [id,name,change] of [
  ['host','alias',b=>b.imports.format_count[1]='alternate'],
  ['host_callbacks-true','callback',b=>b.callback_state='unmount'],
  ['host_callbacks-true','module',b=>b.imports.host_timer_function[0]='./elsewhere.mjs'],
  ['typed_host-true','signature',b=>b.host_signatures.mark[1]='bool'],
  ['typed_host-true','extra',b=>b.imports.extra=['./other.mjs','extra']],
  ['revised','export',b=>b.export_only=['unmount']],
]) {
  const b=load(config(id));
  change(b);
  deny(name,input(id),save(file(name+'.json'),b),unknown);
}
for(const name of ['duplicate-signatures','duplicate-imports']) {
  deny(name,input('host'),join(work,'audit/manifests',name+'.json'),
    'shared bindings JSON: duplicate binding symbol at line 1 column 52');
}
deny('policy',input('host'),config('host'),usage,['--host-bindings',join(root,'counter-host-bindings.json')]);
deny('mode',input('original'),config('original'),usage,['--live-payloads']);
deny('missing',input('host'),save(file('none.json'),{}),'standalone input cannot carry host authority');
assert.equal(Object.keys(result.controls).length,23);
save(file('report.json'),result);
console.log('Reviewed CLI 101 valid pairs, repaired keyword pair, 2 current byte modules, 45 refusals, 7 host repeats and 23 controls');
