// The small u32/bool corpus run by verify_differential. Change the generator
// settings and the reviewed outcomes together, never learn them from a run.
import assert from 'node:assert/strict';

export const sharedProfile = {
  seed: 5000, programs: 12, exports: 8, inputs: 24, probes: 6, depth: 1, types: 'u32,bool',
  without: 'generic,generic-closure,closure,closure-mut,option-closure,array,usize,enum,result,record,checked,for',
};

// Only completed native-vs-shared comparisons supply a call count.
const requiredCalls = new Map([
  [5000, 712], [5002, 712], [5004, 712], [5005, 752], [5006, 632],
  [5007, 672], [5008, 792], [5009, 672], [5011, 672],
]);
// Match the entire stderr from a clean exit 1, before grouping or trimming.
const blockBudget = 'LLBC emission failed: scalar Core block budget exceeded\n';
const requiredRefusals = new Map([[5001, blockBudget], [5003, blockBudget], [5010, blockBudget]]);

export function checkSharedProfile(compared, refused) {
  for (const [seed, calls] of requiredCalls) {
    assert.equal(compared.get(seed), calls, `shared seed ${seed} must compile and agree on ${calls} calls`);
  }
  for (const [seed, expected] of requiredRefusals) {
    assert.equal(refused.get(seed), expected, `shared seed ${seed} must refuse at the scalar Core block budget`);
  }
  assert.equal(compared.size, requiredCalls.size, 'unexpected shared admission');
  assert.equal(refused.size, requiredRefusals.size, 'unexpected shared refusal');
}
