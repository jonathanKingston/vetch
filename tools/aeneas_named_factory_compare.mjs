// Bind the fresh proofs to the retained compiler and the packaged LLBC path.
// Compare published bytes before the browser imports these files.
import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {hash,load,matchPair,matchReference,root,run,save,success} from './cli_parity/checks.mjs';
const [base,pkg,reference]=process.argv.slice(2).map(v=>resolve(v));
const proof=load(join(base,'report.json'));
assert.equal(proof.complete,true);
const emitter=join(pkg,'llbc-emit-js-shared');
assert.equal(hash(emitter),load(join(pkg,'package.json')).sha256);
const flags=['--host-bindings',join(root,'emitter/NAMED-CALLBACK-HOSTS.json'),'--named-callbacks'];
const rows={};
for (const id of ['forwarded','repeated']) {
  const dir=join(base,id), file=n=>join(dir,n);
  assert.equal(hash(file('report.json')),proof.results[id].receipt);
  const record=load(file('report.json'));
  assert.equal(record.complete,true);
  assert.equal(record.controls,16);
  for (const [n,sha] of Object.entries(record.hashes)) assert.equal(hash(file(n)),sha);
  for (const profile of ['ordinary','compact']) {
    const output=n=>file(join(profile,n));
    for (const [n,sha] of Object.entries(record.modules[profile])) assert.equal(hash(output(n)),sha);
    for (const [name,command,options] of [['reference',reference,[]],['packaged',emitter,flags]]) {
      const dest=output(name+'.mjs');
      success(run(command,[file('Named.llbc'),dest,output('bindings.json'),...options],{PATH:''}),id+' '+name);
      (name==='reference'?matchReference:matchPair)(dest,output(name==='reference'?'legacy.mjs':'llbc.mjs'));
    }
    matchPair(output('packaged.mjs'),output('aeneas.mjs'));
    rows[id+'-'+profile]={input:hash(file('Named.llbc')),bindings:hash(output('bindings.json')),
      reference:hash(output('reference.mjs')),shared:hash(output('packaged.mjs')),
      types:hash(output('aeneas.d.mts'))};
  }
}
save(join(base,'comparison.json'),{complete:true,reference:hash(reference),packaged:hash(emitter),rows});
console.log('Verified named callback artifacts for both layouts and build profiles');
