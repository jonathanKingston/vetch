// Include every argument from the existing generics.mjs suite and expand the
// cross products at arithmetic boundaries. No generated expectations.
export const names = ['pick_u32','pick_bool','pick_i32','square_total','rect_total','mixed',
  'scores','sides_total','repeated','chosen_total','swapped_left','swapped_flag','make_pair','tiles'];
const words = [0,1,7,0x3fffffff,0x40000000,0x7fffffff,0x80000000,0xffffffff];
const signed = [0,1,-1,-7,0x7fffffff,-0x80000000];
const flags = [false,true];
const cases = [['sides_total'], ['repeated',1,2000]];
for (const a of words) {
  cases.push(['square_total',a]);
  for (const count of [0,1,3,128]) cases.push(['repeated',a,count]);
  for (const flag of flags) cases.push(['tiles',a,flag]);
  for (const b of words) {
    cases.push(['rect_total',a,b],['scores',a,b],['swapped_left',a,b]);
    for (const h of [0,1,0xffffffff]) cases.push(['mixed',a,b,h]);
    for (const flag of flags) cases.push(['pick_u32',flag,a,b],['chosen_total',flag,a,b]);
  }
}
for (const a of flags) for (const b of flags) {
  cases.push(['swapped_flag',a,b],['pick_bool',true,a,b],['pick_bool',false,a,b]);
}
for (const a of signed) for (const b of signed) {
  cases.push(['make_pair',a,b],['pick_i32',true,a,b],['pick_i32',false,a,b]);
}
export const expected = {valid:496, panics:322, invalid:13};
export const input = cases.map(row => row.join(' ')).join('\n') + '\n';

export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('wrong generic surface');
  const answers = native.trim().split('\n');
  if (answers.length !== cases.length) throw Error('incomplete native answers');
  let panics = 0, invalid = 0;
  for (const [i,[name,...args]] of cases.entries()) {
    const expected = answers[i];
    let actual;
    try {
      actual = api[name](...args);
    } catch (e) {
      if (expected !== 'panic' || e.constructor !== Error || e.message !== 'Rust panic') throw e;
      panics++;
      continue;
    }
    if (name === 'make_pair') {
      if (Object.getPrototypeOf(actual) !== Object.prototype || Reflect.ownKeys(actual).join() !== 'left,right')
        throw Error('unexpected signed record layout');
      const value = [actual.left,actual.right].join();
      actual.left = actual.right = 9;
      const other = api[name](...args);
      if (actual === other || [other.left,other.right].join() !== value) throw Error('reused record');
      actual = value;
    }
    if (expected === 'panic' || String(actual) !== expected) throw Error('mismatch at ' + cases[i]);
  }
  for (const [name,args,kind] of [
    ['pick_u32',[1,0,0],'bool'],['pick_bool',[true,false,0],'bool'],
    ['pick_i32',[true,1,0.5],'i32'],['make_pair',[-0,1],'i32'],
    ['make_pair',[1,0x80000000],'i32'],['tiles',[1,0],'bool'],
    ...[NaN,Infinity,-1,0.1,2 ** 32,'1',1n].map(bad => ['chosen_total',[true,1,bad],'u32']),
  ]) {
    try { api[name](...args); } catch (e) {
      if (e.constructor !== (kind === 'bool' ? TypeError : RangeError) ||
          e.message !== 'Expected a Rust ' + kind) throw e;
      invalid++;
      continue;
    }
    throw Error('unexpected admission at ' + name);
  }
  return {valid: cases.length - panics, panics, invalid};
}
