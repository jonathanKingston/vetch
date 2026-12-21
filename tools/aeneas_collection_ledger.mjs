import assert from 'node:assert/strict';
import {requireLeanSuccess} from './lean_rejection.mjs';

export function verifyCollectionLedger(ok, module, names) {
  requireLeanSuccess(ok,module,"'CollectionWitness.json_matches' depends on axioms:");
  const ledger=[...ok.stdout.matchAll(/^'CollectionWitness\.(\w+)' depends on axioms: \[([^\]]*)\]/gm)];
  assert.deepEqual(ledger.map(m=>m[1]),names);
  const owned='alloc.string.String.Insts.CoreConvertFromShared0Str.from';
  const text=['core.str.Str.trim','core.str.Str.is_empty',owned];
  const remove=['alloc.vec.Vec.remove'];
  for (const [,name,list] of ledger) {
    const deps=list.split(/,\s*/).filter(x=>!['propext','Quot.sound','Classical.choice'].includes(x));
    const allowed=['source_eq0','source_eq1'].includes(name)?[...text,...remove]:
      ['select_body','select_loop','source_eq4','copy_eq','map_body','map_loop','source_eq5'].includes(name)
        ?['alloc.string.String.as_str',owned]:
      ['restore_body','restore_loop','restore_eq'].includes(name)?['alloc.string.String.as_str',...text]:
      name==='callee_eq0'?text:['edit_body','edit_loop'].includes(name)?[owned]:
      ['body_eq','loop_eq','worker_eq','callee_eq1','callee_eq2','clear_body','clear_loop',
        'source_eq3'].includes(name)?remove:[];
    assert.deepEqual(deps.sort(),allowed.map(x=>module+'.'+x).sort(),name);
  }
}
