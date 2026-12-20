// The same receiver and row objects remain observable across validation,
// the independent bounds check, and the final field projection.
function check(value, message) {
  if (!value) throw Error('row read: ' + message);
}
function trace(api, name, mode, cut = 0) {
  const log = [], token = {};
  const point = event => {
    log.push(event);
    if (log.length === cut) throw token;
  };
  let lengths = 0;
  const row = new Proxy({tag: 17, active: false}, {
    getOwnPropertyDescriptor(target, key) {
      point('own ' + key);
      return Reflect.getOwnPropertyDescriptor(target, key);
    },
    get(target, key) {
      point('read ' + key);
      return target[key];
    }
  });
  const rows = new Proxy([row, row], {
    get(array, key) {
      point('array ' + key);
      if (key === 'length' && ++lengths === 4) {
        if (mode === 'shrink') return 0;
        if (mode === 'alias') {
          row.tag = 23;
          row.active = true;
        }
      }
      if (mode === 'replace' && key !== 'length' && lengths === 4)
        return {tag: 91, active: true};
      return array[key];
    }
  });
  try {
    return {log, result: api[name](rows)};
  } catch (e) {
    if (e === token) return {log, injected: true};
    if (mode === 'shrink' && e?.name === 'Error' && e.message === 'Rust panic')
      return {log, panic: true};
    throw e;
  }
}

function invalid(fn, input) {
  let error;
  try { fn(input); } catch (e) { error = e; }
  check(error instanceof TypeError && error.message === 'Invalid Rust value', 'invalid input');
}

export function rowReadChecks(legacy, llbc, aeneas) {
  const stats = {histories: 0, cuts: 0, invalid: 0, stricter: 0};
  for (const name of ['tags', 'active']) {
    for (const mode of ['stable', 'replace', 'alias', 'shrink']) {
      const expected = trace(legacy, name, mode);
      const value = name === 'tags'
        ? (mode === 'replace' ? 91 : mode === 'alias' ? 23 : 17)
        : mode !== 'stable';
      check(mode === 'shrink' ? expected.panic : expected.result === value, name + ' ' + mode);
      const same = (a, b) => JSON.stringify(a) === JSON.stringify(b);
      for (const api of [llbc, aeneas]) check(same(trace(api, name, mode), expected), 'history');
      stats.histories++;
      for (let cut = 1; cut <= expected.log.length; cut++) {
        const stopped = trace(legacy, name, mode, cut);
        check(stopped.injected && same(stopped.log, expected.log.slice(0, cut)), 'exception prefix');
        for (const api of [llbc, aeneas])
          check(same(trace(api, name, mode, cut), stopped), 'exception identity and order');
        stats.cuts++;
      }
    }
    const valid = Object.freeze({tag: 0xffffffff, active: false});
    for (const bad of [null, {}, [null], [{}], [valid, {tag: 5, active: 1}],
                       [{tag: -1, active: true}], [{tag: 2 ** 32, active: false}],
                       [Object.create(valid)]]) {
      for (const api of [legacy, llbc, aeneas]) invalid(api[name], bad);
      stats.invalid++;
    }
    for (const api of [legacy, llbc, aeneas]) {
      const edge = Object.freeze([{tag: -0, active: true}, valid]);
      check(Object.is(api.tags(edge), -0) && api.active(edge) === false, 'edge');
      check(api.tags([valid]) === 0xffffffff, 'maximum tag');
      let error;
      try { api[name](name === 'tags' ? [] : [valid]); } catch (e) { error = e; }
      check(error?.name === 'Error' && error.message === 'Rust panic', 'bounds');
    }
    // The reference returns a malformed late projection. Both live
    // backends intentionally reject it at the checked scalar boundary.
    const changing = () => {
      let reads = 0;
      const key = name === 'tags' ? '0' : '1';
      return new Proxy([valid, valid], {get(t, k) {
        if (k === key && ++reads === 2) return {tag: 'invalid', active: 'invalid'};
        return t[k];
      }});
    };
    check(legacy[name](changing()) === 'invalid', 'reference late projection');
    for (const api of [llbc, aeneas]) invalid(api[name], changing());
    stats.stricter++;
  }
  return stats;
}
