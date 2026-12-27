// Run the immutable production reference and the packaged standalone LLBC
// compiler on exactly the LLBC retained by the Aeneas proof invocation.
import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,Contracts,hash,load,matchPair,matchReference,moduleAt,pair,run,save,success} from './cli_parity/checks.mjs';
import {pairRoles,checkPair} from './aeneas_pair_checks.mjs';

const [out,pkg,reference,scalar]=process.argv.slice(2).map(s=>resolve(s));
assert.equal(process.argv.length,6);
const file=k=>join(out,k);
const direct=join(pkg,'llbc-emit-js-standalone');
assert.equal(hash(direct),load(join(pkg,'package.json')).standalone);
assert.equal(hash(scalar),hash(file('scalar.mjs')));
const report=load(file('report.json'));
assert.equal(report.revision,success(run('git',['rev-parse','HEAD']),'revision').trim());
assert.equal(report.complete,true);
assert.equal(report.source,hash('tools/aeneas_pair_fixture.rs'));
for(const [path,digest] of Object.entries(report.inputs))assert.equal(hash(file(path)),digest,path);
const names=pairRoles.map(r=>r.name);
for(const [label,exe] of [['reference',reference],['llbc',direct]]){
  const target=file(label+'.mjs');
  absent(pair(target));
  success(run(exe,[file('Updates.llbc'),target,file('bindings.json')],{PATH:''}),label);
  if(label==='reference')matchReference(target,file('legacy.mjs'));
}
const [original,llbc]=await Promise.all(['reference','llbc'].map(s=>moduleAt(file(s+'.mjs'))));
mkdirSync(file('cross-check'));
const contracts=new Contracts(file('cross-check'));
const before=await contracts.surface(file('reference.mjs'),names);
contracts.compare(before,await contracts.surface(file('llbc.mjs'),names),Object.fromEntries(names.map(n=>[n,n])));
const checks={},output={};
for(const role of pairRoles){
  const name=role.name,js=file(name+'/aeneas.mjs');
  contracts.compare(before,await contracts.surface(js,[name]),{[name]:name});
  checks[name]=checkPair(role,original,llbc,await moduleAt(js));
  output[name]=pair(js).map(hash);
}
contracts.check();
assert.deepEqual(checks,report.checks);
for(const label of ['llbc','reference'])output[label]=pair(file(label+'.mjs')).map(hash);
save(file('comparison.json'),{complete:true,reference:hash(reference),standalone:hash(direct),scalar:hash(scalar),checks,output});
console.log('State pairs across original, LLBC and Aeneas',checks);
