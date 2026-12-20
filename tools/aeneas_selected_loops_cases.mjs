// Use the unchanged LLBC loop driver and its row numbers. Exports 3 and 7
// require outer transfers or an infinite loop which Aeneas still rejects.
export const names = ['calls','rotate','initialized','classify','ignored','record'];
export const expected = {valid:195, panics:23, invalid:60};
const ids = [1,0,2,4,5,6], arities = [2,3,1,2,2,2];
const rows = [];
for (const [i, id] of ids.entries()) {
  for (const n of [0,1,2,3,7,16]) {
    for (const a of [0,1,7,2147483648,4294967294,4294967295]) {
      rows.push({id, i, args:[n,a,9]});
    }
  }
}
for (const n of [100000,100001]) rows.push({id:0, i:1, args:[n,7,9]});
export const input = rows.map(({id,args}) => [id,...args].join(' ')).join('\n') + '\n';
export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('selected loop exports');
  const answers = native.trim().split('\n');
  if (answers.length !== rows.length) throw Error('incomplete loop oracle');
  let panics = 0, invalid = 0;
  for (const [r, {i,args}] of rows.entries()) {
    const name = names[i], result = answers[r];
    let value;
    try { value = api[name](...args.slice(0, arities[i])); }
    catch (e) {
      if (result !== 'panic' || e.constructor !== Error || e.message !== 'Rust panic') throw e;
      panics++;
      continue;
    }
    if (result === 'panic') throw Error('expected panic ' + r);
    if (name === 'record') {
      const {enabled, value: word} = JSON.parse(result);
      if (Object.keys(value).sort().join() !== 'enabled,value' || value.enabled !== enabled ||
          !Object.is(value.value, word)) throw Error('wrong loop record ' + r);
    } else if (!Object.is(value, result === 'unit' ? undefined : JSON.parse(result))) throw Error(name + ' row ' + r);
  }
  const a = api.record(0,7), b = api.record(0,7);
  a.value = 11;
  if (b.value !== 7 || !Object.is(api.rotate(0,-0,1),-0) || !Object.is(api.rotate(1,1,-0),-0))
    throw Error('record alias or signed zero');
  const hostile = {valueOf() { throw Error('coercion'); }};
  for (const [i,name] of names.entries()) {
    for (let j = 0; j < arities[i]; j++) {
      for (const value of [hostile,1n,NaN,-1,4294967296]) {
        const args = Array(arities[i]).fill(0);
        args[j] = value;
        try { api[name](...args); }
        catch (e) { if (e.constructor !== RangeError) throw e; invalid++; continue; }
        throw Error('accepted invalid ' + name + ' argument ' + j);
      }
    }
  }
  return {valid:rows.length-panics,panics,invalid};
}
