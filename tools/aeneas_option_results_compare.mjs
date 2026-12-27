import assert from 'node:assert/strict';
import {mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {absent,Contracts,hash,load,matchPair,matchReference,moduleAt,pair,run,save,success} from './cli_parity/checks.mjs';
import {malformedWords} from './aeneas_unit_result_checks.mjs';
import {suites,checkInputs,nativeCases} from './aeneas_result_input_checks.mjs';
import {checkOptionResults} from './aeneas_option_result_checks.mjs';

const [dir,pkg,reference]=process.argv.slice(2).map(s=>resolve(s));
const suite=process.argv[5]??'option_results',option=suite==='option_results';
assert(option||Object.hasOwn(suites,suite));
assert.equal(process.argv.length,option?5:6);
const file=n=>join(dir,n);
const direct=join(pkg,'llbc-emit-js-standalone');
assert.equal(hash(direct),load(join(pkg,'package.json')).standalone);
const reviewed=join(pkg,'llbc-emit-js-reviewed');
assert.equal(hash(reviewed),load(join(pkg,'package.json')).reviewed);
const report=load(file('report.json'));
assert.equal(report.revision,success(run('git',['rev-parse','HEAD']),'revision').trim());
assert.equal(report.complete,true);
assert.equal(report.source,hash('tools/cli_equivalence/'+suite+'.rs'));
for(const [name,digest] of Object.entries(report.inputs))assert.equal(hash(file(name)),digest,name);
const checks={},output={},differences={},names=option?['wrap','reject','presence']:suites[suite];
// Some Option edges omit unused receiver slots. Require exact repetition
// within each backend and identical public declarations across them.
for(const [key,exe] of [['reference',reference],['packaged',direct],['repeated',direct],['reviewed',reviewed]]){
  const js=file(key+'.mjs');
  absent(pair(js));
  success(run(exe,[file('Options.llbc'),js,file('bindings.json')],{PATH:''}),key);
}
matchReference(file('reference.mjs'),file('legacy.mjs'));
matchPair(file('packaged.mjs'),file('reviewed.mjs'));
matchPair(file('packaged.mjs'),file('repeated.mjs'));
matchPair(file('aeneas.mjs'),file('repeat.mjs'));
if(!option)matchPair(file('aeneas.mjs'),file('packaged.mjs'));
assert.equal(hash(file('aeneas.d.mts')),hash(file('packaged.d.mts')));
mkdirSync(file('strict'));
const contracts=new Contracts(file('strict'));
const before=await contracts.surface(file('reference.mjs'),names);
for(const name of ['reference','packaged','aeneas']){
  const js=file(name+'.mjs');
  contracts.compare(before,await contracts.surface(js,names),Object.fromEntries(names.map(n=>[n,n])));
  const api=await moduleAt(js);
  if(!option)assert.equal(nativeCases(suite,api,load(file('native.json'))),report.native);
  else for(const [x,b,...expected] of load(file('native.json'))){
    assert.deepEqual([api.wrap({value:x}),api.wrap(null),api.reject({value:b},x),api.reject(null,x),
      api.presence({value:x}),api.presence(null)],expected);
  }
  const legacy=await moduleAt(file('reference.mjs'));
  checks[name]=option?checkOptionResults(legacy,api):checkInputs(suite,legacy,api);
  assert.deepEqual(checks[name],report.checks);
  if(suite==='unit_results'){
    differences[name]=malformedWords(api,name==='reference'?'reference':'shared');
  }
  output[name]=pair(js).map(hash);
}
contracts.check();
save(file('comparison.json'),{complete:true,reference:hash(reference),standalone:hash(direct),checks,output,
  ...(suite==='unit_results'?{malformedWordReadCounts:differences}:{})});
console.log(suite,'across original, packaged LLBC and Aeneas',checks);
