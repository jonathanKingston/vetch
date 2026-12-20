// Reuse the reference-declaration inputs across independently frozen cohorts.
// These are observation tests on valid values. A property operation can
// interrupt a call, including after an earlier write has committed.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import ts from 'typescript-legacy-parser';
import {artifacts,Contracts,load,moduleAt,read,save} from '../../cli_parity/checks.mjs';
import {example} from './examples.mjs';
import {observe} from '../module_link/vectors.mjs';

const [dir,scalar]=process.argv.slice(2).map(x=>resolve(x));
const dest=join(dir,'observations');
mkdirSync(dest);
const types=new Contracts(dest);
const report=load(join(dir,'report.json'));

function live(fn,inputs,cut) {
  const trace=[],proxies=new WeakMap(),raws=new WeakMap(),fault={};
  function point(...site) {
    trace.push(site);
    if(trace.length===cut) throw fault;
  }
  function watch(t,path) {
    if(!t||typeof t!=='object'||raws.has(t)) return t;
    if(proxies.has(t)) return proxies.get(t);
    const proxy=new Proxy(t,{
      get(t,k) {point(path,'get',String(k));return watch(Reflect.get(t,k,t),path+'.'+String(k));},
      getOwnPropertyDescriptor(t,k) {point(path,'own',String(k));return Reflect.getOwnPropertyDescriptor(t,k);},
      has(t,k) {point(path,'has',String(k));return Reflect.has(t,k);},
      set(t,k,v) {point(path,'set',String(k));return Reflect.set(t,k,raws.get(v)??v,t);},
      deleteProperty(t,k) {point(path,'delete',String(k));return Reflect.deleteProperty(t,k);},
      ownKeys(t) {point(path,'ownKeys');return Reflect.ownKeys(t);},
      getPrototypeOf(t) {point(path,'proto');return Reflect.getPrototypeOf(t);},
    });
    proxies.set(t,proxy);raws.set(proxy,t);
    return proxy;
  }
  const values=structuredClone(inputs),args=values.map((v,i)=>watch(v,String(i)));
  let ret;
  try {ret=fn(...args);} catch(e) {
    if(e===fault) return {trace:[...trace],values,injected:true};
    assert(e instanceof Error);
    return {trace:[...trace],values,failure:[e.name,e.message]};
  }
  // Copy the observed trace before any inspection of a returned alias.
  return {trace:[...trace],values,ret,alias:args.findIndex(v=>v&&typeof v==='object'&&v===ret)};
}

const summary={};
for(const [id,row] of Object.entries(report.cases)) {
  if(!row.reference.js||!row.candidate.js) continue;
  const [cohort,slug,mode]=id.split('/');
  const root=join(dir,cohort+'-'+slug);
  const [a,b]=['oracle','candidate'].map(side=>join(root,mode+'-'+side+'.mjs'));
  for(const [file,art] of [[a,row.reference],[b,row.candidate]])
    assert.deepEqual(artifacts(file).map(x=>x.sha256),[art.js,art.ts]);
  const file=a.slice(0,-4)+'.d.mts';
  const dts=ts.createSourceFile(file,read(file),ts.ScriptTarget.Latest,true);
  const decls=dts.statements.filter(ts.isFunctionDeclaration);
  const names=decls.map(d=>d.name.text);
  assert(names.length);
  const feature=cohort==='features';
  if(!feature&&!decls.some(d=>d.parameters.some(p=>/[{]|Array/.test(p.type.getText())))) continue;
  const stats=summary[cohort]??={additionalCalls:0,histories:0,cuts:0};
  if(feature) {
    copyFileSync(scalar,join(root,'scalar.mjs'));
    types.compare(await types.surface(a,names),await types.surface(b,names),
      Object.fromEntries(names.map(n=>[n,n])));
  }
  const before=await moduleAt(a),after=await moduleAt(b);
  for(const decl of decls) {
    const name=decl.name.text;
    for(let seed=0;seed<6;seed++) {
      const inputs=decl.parameters.map((p,i)=>example(p.type,seed+i));
      const label=id+' '+name+' seed '+seed;
      if(feature) {
        const expected=observe(before[name],inputs);
        if(expected.failure) assert.deepEqual(expected.failure,['Error','Rust panic'],label);
        assert.deepEqual(observe(after[name],inputs),expected,label);
        stats.additionalCalls++;
      }
      if(!inputs.some(v=>v&&typeof v==='object')) continue;
      const expected=live(before[name],inputs);
      if(expected.failure) assert.deepEqual(expected.failure,['Error','Rust panic'],label);
      assert.deepEqual(live(after[name],inputs),expected,label);
      stats.histories++;
      for(let cut=1;cut<=expected.trace.length;cut++) {
        const prefix=live(before[name],inputs,cut);
        assert.equal(prefix.injected,true,label);
        assert.deepEqual(live(after[name],inputs,cut),prefix,label+' cut '+cut);
        stats.cuts++;
      }
    }
  }
}
// Scenarios and runtime already check ordinary calls on the earlier
// cohorts. Keep each set's own history and failure-prefix counts fixed.
assert.deepEqual(summary,{
  features:{additionalCalls:240,histories:144,cuts:1164},
  audit:{additionalCalls:0,histories:324,cuts:4444},
  isolated:{additionalCalls:0,histories:114,cuts:1138},
  extra:{additionalCalls:0,histories:129,cuts:1021},
  modules:{additionalCalls:0,histories:576,cuts:4749},
});
types.check();
save(join(dest,'results.json'),summary);
console.log('LLBC live property histories',summary);
