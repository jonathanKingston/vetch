// Exercise both compiler outputs from the immutable inventory without
// changing the inclusion rule or relying on the candidate for expectations.
import assert from 'node:assert/strict';
import {copyFileSync,mkdirSync} from 'node:fs';
import {join,resolve} from 'node:path';
import {artifacts,Contracts,load,moduleAt,save} from '../../cli_parity/checks.mjs';
import {calls,observe} from '../module_link/vectors.mjs';

import {isolated} from './isolated_calls.mjs';
import {checkAdmissions} from './admissions.mjs';

const [dir,scalar]=process.argv.slice(2).map(x=>resolve(x));
const report=load(join(dir,'report.json'));
const dest=join(dir,'scenarios');
mkdirSync(dest);
const types=new Contracts(dest);
const outcomes={};
for(const [cohort,expected,vectors] of [['isolated',45,isolated],['extra',42,calls]]) {
  const rows=Object.entries(report.cases).filter(([id,row])=>id.startsWith(cohort+'/')&&row.reference.js);
  assert.equal(rows.length,expected,cohort);
  let comparisons=0;
  for(const [id,row] of rows) {
    const [,slug,mode]=id.split('/');
    const root=join(dir,cohort+'-'+slug);
    copyFileSync(scalar,join(root,'scalar.mjs'));
    const apis=[],surfaces=[];
    let name;
    for(const [side,art] of [['oracle',row.reference],['candidate',row.candidate]]) {
      const file=join(root,mode+'-'+side+'.mjs');
      assert.deepEqual(artifacts(file).map(x=>x.sha256),[art.js,art.ts]);
      const m=await moduleAt(file);
      name??=Object.keys(m)[0];
      surfaces.push(await types.surface(file,[name]));
      apis.push(m[name]);
    }
    types.compare(...surfaces,{[name]:name});
    assert.ok(Object.hasOwn(vectors,name),name);
    for(const args of vectors[name]) {
      const expected=observe(apis[0],args);
      if(expected.failure) assert.deepEqual(expected.failure,['Error','Rust panic']);
      assert.deepEqual(observe(apis[1],args),expected,id+' '+comparisons);
      comparisons++;
    }
  }
  assert.equal(comparisons,cohort==='isolated'?130:112);
  outcomes[cohort]={commands:rows.length,comparisons};
}
await checkAdmissions(dir,report,types);
types.check();
save(join(dest,'results.json'),outcomes);
console.log('Isolated LLBC runtime and TS',outcomes);
