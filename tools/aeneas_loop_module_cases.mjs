// The existing native driver includes all returning roots. A call to the
// eighth root never produces a row. Its separate evidence is the kernel
// proof, bounded Core execution and an instrumented JS dispatch prefix.
import * as six from './aeneas_selected_loops_cases.mjs';
import * as outer from './aeneas_outer_break_cases.mjs';

export const names=['rotate','calls','initialized','nested','classify','ignored','record','endless'];
export const input=six.input+outer.input;
export const expected={valid:252,panics:23,invalid:76,cyclic:1};
export function check(api,rows) {
  if(Object.keys(api).sort().join()!==[...names].sort().join()||
      typeof api.endless!=='function'||api.endless.length!==0)
    throw Error('whole loop module surface');
  const selected=group=>Object.fromEntries(group.names.map(k=>[k,api[k]]));
  const split=six.input.trimEnd().split('\n').length;
  const lines=rows.trimEnd().split('\n');
  const a=six.check(selected(six),lines.slice(0,split).join('\n'));
  const b=outer.check(selected(outer),lines.slice(split).join('\n'));
  return {valid:a.valid+b.valid,panics:a.panics,invalid:a.invalid+b.invalid,cyclic:1};
}
