// A bounded observation of the generated state dispatcher. This is a
// diagnostic copy. The module, declarations and browser inputs are unchanged.
import assert from 'node:assert/strict';
import {runInNewContext} from 'node:vm';

export function observeCycle(js) {
  const entry=[...js.matchAll(/^export \{ (\$s\d+_entry) as endless \};$/gm)];
  assert.equal(entry.length,1);
  const exports=/^export \{ \$s\d+_entry as \w+ \};$/gm;
  const dispatcher=/(let (\$s\d+_state) = 0;\s+let (\$s\d+_incoming) = \[(?:\s*\$s\d+_argument,?)*\s*\];\s+while \(true\) \{)/g;
  const loops=js.match(/while \(true\) \{/g);
  assert(loops?.length&&loops.length===js.match(dispatcher)?.length,'unexpected loop dispatcher');
  assert(!js.includes('__observe'));
  const instrumented=js.replace(exports,'').replace(dispatcher,'$1\n__observe($2,$3);');
  const stop=Symbol(), states=[];
  const __observe=(label,incoming)=>{
    if (states.length===1281) throw stop;
    states.push([label,...incoming]);
  };
  assert.throws(()=>runInNewContext(instrumented+'\n'+entry[0][1]+'();',{__observe},
    {timeout:5000}),e=>e===stop,'missing exact prefix sentinel');
  // Entry plus 256 repetitions of the path through both state representatives.
  const rounds=[[1,0,0],[2,0,0],[1,0,1],[3,0,1],[4,0,1]];
  assert.deepEqual(states[0],[0,0]);
  for(let i=1;i<states.length;i++)assert.deepEqual(states[i],rounds[(i-1)%5]);
  return {dispatches:states.length,rounds:256};
}
