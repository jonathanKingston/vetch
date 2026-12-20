// Read the same native rows in Node and Chromium. Rust integers have a
// single zero, so exercise JavaScript's two signs separately at the ABI.
export const names = ['checked_sub', 'recover', 'chain', 'nested', 'widen'];
export function check(api, native) {
  if (Object.keys(api).sort().join() !== [...names].sort().join()) throw Error('unexpected exports');
  const seen = new Set();
  function observe(a, b, tag, n) {
    const v = api.checked_sub(a, b);
    if (Object.getPrototypeOf(v) !== Object.prototype || Reflect.ownKeys(v).join() !== tag ||
        !Object.is(v[tag], n)) throw Error('wrong Result for ' + a + ', ' + b);
  }
  const inputs = [0, 1, 2, 7, 0x7fffffff, 0x80000000, 0xfffffc17, 0xfffffc18, 0xfffffffe, 0xffffffff];
  const triples = new Set();
  let first = 0, second = 0, overflow = 0;
  function chain(a, b, c, tag, n) {
    let v;
    try { v = api.chain(a, b, c); } catch (e) {
      if (tag !== 'panic' || e.constructor !== Error || e.message !== 'Rust panic') throw e;
      return;
    }
    if (tag === 'panic' || Object.getPrototypeOf(v) !== Object.prototype ||
        Reflect.ownKeys(v).join() !== tag || !Object.is(v[tag], n)) throw Error('wrong chained Result');
  }
  let panics = 0;
  function nested(a, b, outer, inner, payload) {
    const v = api.nested(a, b);
    function unpack(result, tag) {
      if (Object.getPrototypeOf(result) !== Object.prototype || Reflect.ownKeys(result).join() !== tag)
        throw Error('wrong nested Result tag for ' + a + ', ' + b);
      return result[tag];
    }
    const value = unpack(v, outer);
    if (!Object.is(inner ? unpack(value, inner) : value, payload)) throw Error('wrong nested Result value');
    return v;
  }
  let conversionPanics = 0;
  function widen(a, b, expected) {
    let value;
    try { value = api.widen(a, b); } catch (error) {
      if (expected !== 'panic' || error.constructor !== Error || error.message !== 'Rust panic') throw error;
      conversionPanics++;
      return;
    }
    if (expected === 'panic') throw Error('missed conversion overflow');
    function field(object, name) {
      if (Object.getPrototypeOf(object) !== Object.prototype || Reflect.ownKeys(object).join() !== name)
        throw Error('wrong error record layout');
      return object[name];
    }
    const result = 'ok' in expected ? field(value, 'ok') : field(field(value, 'err'), 'code');
    if (!Object.is(result, expected.ok ?? expected.err.code)) throw Error('wrong converted result');
    return value;
  }
  function recover(a, b) {
    try { return api.recover(a, b); } catch (e) {
      if (e.constructor !== Error || e.message !== 'Rust panic') throw e;
      return 'panic';
    }
  }
  for (const line of native.trim().split('\n')) {
    const row = JSON.parse(line);
    if (typeof row[2] === 'number') {
      const [a, b, c, tag, n] = row;
      const key = a + '/' + b + '/' + c;
      if (row.length !== 5 || ![a, b, c].every(v => inputs.includes(v)) || triples.has(key))
        throw Error('invalid native triple');
      triples.add(key);
      const x = a - b, y = x - c;
      const arm = x < 0 || y < 0 ? 'err' : x + y > 0xffffffff ? 'panic' : 'ok';
      const value = x < 0 ? -x : y < 0 ? -y : arm === 'panic' ? 0 : x + y;
      if (tag !== arm || n !== value) throw Error('invalid native chain ' + key);
      chain(a, b, c, tag, n);
      if (x < 0) first++;
      else if (y < 0) second++;
      else if (arm === 'panic') overflow++;
      continue;
    }
    const [a, b, tag, n, recovered, outer, inner, payload, widened] = row;
    if (row.length !== 9 || outer !== tag || inner !== (a < b ? '' : a === b ? 'err' : 'ok') ||
        payload !== (a === b ? true : n)) throw Error('invalid native nested row');
    const key = a + '/' + b;
    if (!inputs.includes(a) || !inputs.includes(b) || seen.has(key) ||
        tag !== (a < b ? 'err' : 'ok') || n !== Math.abs(a - b)) throw Error('invalid native row');
    seen.add(key);
    observe(a, b, tag, n);
    nested(a, b, outer, inner, payload);
    const converted = a >= b ? {ok:n} : n === 0xffffffff ? 'panic' : {err:{code:n+1}};
    if (JSON.stringify(widened) !== JSON.stringify(converted)) throw Error('invalid native conversion');
    widen(a, b, widened);
    const value = tag === 'err' ? n + 1000 : n === 0 ? 100 : n;
    if (recovered !== (value > 0xffffffff ? 'panic' : value) ||
        !Object.is(recover(a, b), recovered)) throw Error('wrong Result match for ' + key);
    if (recovered === 'panic') panics++;
  }
  if (seen.size !== inputs.length ** 2) throw Error('missing input pairs');
  if (triples.size !== inputs.length ** 3 || first !== 450 || second !== 309 || overflow !== 115)
    throw Error('missing chain cases');
  chain(-0, 0, 0, 'ok', -0);
  chain(0, -0, -0, 'ok', 0);
  chain(-0, -0, 1, 'err', 1);
  chain(-0, 1, 0, 'err', 1);
  if (conversionPanics !== 1) throw Error('wrong count of From failures');
  widen(-0, 0, {ok:-0});
  widen(0, -0, {ok:0});
  widen(-0, 1, {err:{code:2}});
  widen(1, -0, {ok:1});
  const changed = widen(1, 4, {err:{code:4}});
  changed.err.code = 0;
  widen(1, 4, {err:{code:4}});
  nested(-0, 0, 'ok', 'err', true);
  nested(0, -0, 'ok', 'err', true);
  nested(-0, 1, 'err', '', 1);
  nested(1, -0, 'ok', 'ok', 1);
  const firstResult = nested(5, 3, 'ok', 'ok', 2);
  firstResult.ok.ok = 42;
  nested(5, 3, 'ok', 'ok', 2);
  observe(-0, 0, 'ok', -0);
  observe(0, -0, 'ok', 0);
  observe(-0, -0, 'ok', 0);
  observe(-0, 1, 'err', 1);
  observe(1, -0, 'ok', 1);
  if (panics !== 9 || recover(-0, 0) !== 100 || recover(0, -0) !== 100 ||
      recover(-0, 1) !== 1001 || recover(1, -0) !== 1) throw Error('Result match boundaries');
  let invalid = 0;
  for (const bad of [-1, 2 ** 32, 1.5, NaN, Infinity, undefined, null, '8', 8n, true, {}]) {
    for (const name of names) for (const args of name === 'chain'
      ? [[bad, 0, 0], [0, bad, 0], [0, 1, bad]] : [[bad, 0], [0, bad]]) {
      try { api[name](...args); } catch (error) {
        if (error.constructor !== RangeError || error.message !== 'Expected a Rust u32') throw error;
        invalid++;
        continue;
      }
      throw Error('accepted invalid u32');
    }
  }
  return {valid: seen.size * 4 + triples.size, panics: panics + overflow + conversionPanics, first, second, signedZero: 21, invalid};
}

// Paired direct returns exercise different Result layouts in the same module.
export const direct = {
  names: ['pair', 'fun'],
  check(api, native) {
    if (Object.keys(api).sort().join() !== 'fun,pair') throw Error('unexpected direct exports');
    const seen = new Set();
    for (const row of native.trim().split('\n')) {
      const [name, args, tag, value] = JSON.parse(row);
      const key = JSON.stringify([name, args]);
      if (seen.has(key) || !['ok', 'err'].includes(tag)) throw Error('bad native row');
      seen.add(key);
      const actual = api[name](...args);
      const expected = name === 'fun' && tag === 'ok' ? undefined : value;
      if (Reflect.ownKeys(actual).join() !== tag || !Object.is(actual[tag], expected))
        throw Error('direct Result mismatch ' + key);
    }
    if (seen.size !== 10 || !Object.is(api.pair(-0, true).ok, -0)) throw Error('missing direct results');
    let invalid = 0;
    for (const bad of [undefined, null, 0, 1, 'true', {}]) {
      for (const call of [() => api.fun(bad), () => api.pair(1, bad)]) {
        try { call(); } catch (error) {
          if (error.constructor !== TypeError || error.message !== 'Expected a Rust bool') throw error;
          invalid++;
          continue;
        }
        throw Error('accepted invalid bool');
      }
    }
    return {valid: seen.size, signedZero: 1, invalid};
  },
};
