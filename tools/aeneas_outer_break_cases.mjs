// Row 3 of the unchanged tools/loop_native.rs driver. Include values at
// either side of both exits. Large outer counts must leave via the early break.
export const names = ['nested'];
const rows = [0,1,2,3,11].flatMap(outer =>
  [0,1,2,3,4,5,6,7,8,20,0xffffffff].map(inner => [outer,inner]));
rows.push([0xffffffff,7],[0xffffffff,0xffffffff]);
export const input = rows.map(([a,b])=>'3 '+a+' '+b+' 0\n').join('');
export const expected = {valid:57, invalid:16};

export function check(api,native) {
  if (Object.keys(api).join()!==names.join()) throw Error('wrong nested loop surface');
  const results=native.trim().split('\n');
  if (results.length!==rows.length) throw Error('incomplete nested loop results');
  for(const [i,[outer,inner]] of rows.entries()) {
    const result=api.nested(outer,inner);
    if (!Number.isSafeInteger(result)||String(result)!==results[i]) throw Error('nested row '+i);
  }
  let invalid=0;
  const object={valueOf(){ throw Error('unexpected coercion'); }};
  for(const bad of [object,1n,NaN,Infinity,0.5,-1,0x100000000,undefined]) {
    for (const args of [[bad,1],[0,bad]]) {
      try { api.nested(...args); }
      catch(e) { if(e.constructor!==RangeError)throw e; invalid++; continue; }
      throw Error('accepted malformed nested argument');
    }
  }
  return {valid:results.length,invalid};
}
