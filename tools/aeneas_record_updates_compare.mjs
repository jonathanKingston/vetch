import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,Contracts,hash,load,matchPair,matchReference,moduleAt,pair,run,save,success} from './cli_parity/checks.mjs';
import {checkTextStore,checkSignedStore,checkUpdates} from './aeneas_record_update_checks.mjs';

const [dir,pkg,reference]=process.argv.slice(2,5).map(s=>resolve(s)),file=name=>join(dir,name);
const signed=process.argv[5]==='--signed-stores';
const text=process.argv[5]==='--text-stores';
assert.equal(process.argv.length,signed||text?6:5);
const direct=join(pkg,'llbc-emit-js-standalone');
assert.equal(hash(direct),load(join(pkg,'package.json')).standalone);
const report=load(file('report.json'));
assert.equal(report.revision,success(run('git',['rev-parse','HEAD']),'revision').trim());
assert.equal(report.complete,true);
for(const [path,digest] of Object.entries(report.inputs))assert.equal(hash(file(path)),digest,path);
for(const [name,exe] of [['reference',reference],['llbc',direct]]){
  const target=file(name+'.mjs');
  absent(pair(target));
  success(run(exe,[file('Updates.llbc'),target,file('bindings.json')],{PATH:''}),name);
  if(name==='reference')matchReference(target,file('legacy.mjs'));
}
const modules=await Promise.all(['reference','llbc','aeneas'].map(s=>moduleAt(file(s+'.mjs'))));
const names=Object.keys(modules[0]);
mkdirSync(file('cross-check'));
const contracts=new Contracts(file('cross-check'));
const before=await contracts.surface(file('reference.mjs'),names);
for(const name of ['llbc','aeneas'])contracts.compare(before,await contracts.surface(file(name+'.mjs'),names),Object.fromEntries(names.map(n=>[n,n])));
contracts.check();
const checks=(text?checkTextStore:signed?checkSignedStore:checkUpdates)(...modules);
assert.deepEqual(checks,report.checks);
save(file('comparison.json'),{complete:true,reference:hash(reference),standalone:hash(direct),checks,
  output:Object.fromEntries(['llbc','reference','aeneas'].map(k=>[k,pair(file(k+'.mjs')).map(hash)]))});
console.log('Live record updates across original, LLBC and Aeneas',checks);
