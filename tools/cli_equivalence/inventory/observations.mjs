import assert from 'node:assert/strict';
import {join,resolve} from 'node:path';
import {load,save} from '../../cli_parity/checks.mjs';
import {observeInventory} from './observe_inventory.mjs';

const [dir,scalar]=process.argv.slice(2).map(x=>resolve(x));
const report=load(join(dir,'report.json'));

const {summary,types,dest}=await observeInventory(dir,scalar,report);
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
