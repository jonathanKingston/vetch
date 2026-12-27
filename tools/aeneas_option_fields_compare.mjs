import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,Contracts,hash,load,matchPair,matchReference,moduleAt,pair,run,save,success} from './cli_parity/checks.mjs';
import {checkOptionFields} from './aeneas_option_field_checks.mjs';

const [dir,pkg,reference]=process.argv.slice(2).map(s=>resolve(s));
assert.equal(process.argv.length,5);
const file=n=>join(dir,n);
const direct=join(pkg,'llbc-emit-js-standalone');
assert.equal(hash(direct),load(join(pkg,'package.json')).standalone);
const report=load(file('report.json'));
assert.equal(report.revision,success(run('git',['rev-parse','HEAD']),'revision').trim());
assert.equal(report.complete,true);
assert.equal(report.source,hash('tools/cli_equivalence/option_fields.rs'));
for(const [name,digest] of Object.entries(report.inputs))assert.equal(hash(file(name)),digest,name);
const checks={},output={},names=['maybe','flag'];
for(const [key,exe] of [['reference',reference],['packaged',direct]]){
  const js=file(key+'.mjs');
  absent(pair(js));
  success(run(exe,[file('Fields.llbc'),js,file('bindings.json')],{PATH:''}),key);
  (key==='reference'?matchReference:matchPair)(js,file(key==='reference'?'legacy.mjs':'llbc.mjs'));
}
mkdirSync(file('strict'));
const contracts=new Contracts(file('strict'));
const before=await contracts.surface(file('reference.mjs'),names);
for(const name of ['reference','packaged','aeneas']){
  const js=file(name+'.mjs');
  contracts.compare(before,await contracts.surface(js,names),{maybe:'maybe',flag:'flag'});
  checks[name]=checkOptionFields(await moduleAt(js));
  assert.deepEqual(checks[name],report.checks.aeneas);
  output[name]=pair(js).map(hash);
}
contracts.check();
save(file('comparison.json'),{complete:true,reference:hash(reference),standalone:hash(direct),checks,output});
console.log('Optional fields across original, packaged LLBC and Aeneas',checks);
