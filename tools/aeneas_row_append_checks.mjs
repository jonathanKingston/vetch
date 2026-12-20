// The borrowed array remains live. Validate the existing rows, then
// observe the original push method, receiver and fresh nominal payload.
function check(ok, what) {
  if (!ok) throw Error('row append: ' + what);
}
function observe(api, name, mode, cut = 0) {
  const trace = [], token = {};
  const visit = text => {
    trace.push(text);
    if (cut === trace.length) throw token;
  };
  const data = {tag: 7, active: true};
  const alias = new Proxy(data, {
    getOwnPropertyDescriptor(row, key) {
      visit('own ' + key);
      return Reflect.getOwnPropertyDescriptor(row, key);
    },
    get(row, key) {
      visit('field ' + key);
      return row[key];
    }
  });
  const rows = [alias, alias];
  let lengths = 0, captured;
  const receiver = new Proxy(rows, {
    get(array, key) {
      visit('get ' + key);
      if (key === 'length' && ++lengths === 2) {
        if (mode === 'shrink') return 1;
        if (mode === 'change') data.tag = 23;
      }
      if (key === 'push' && mode !== 'builtin') return function(item) {
        check(this === receiver && arguments.length === 1, 'receiver');
        captured = item;
        visit('called');
        if (mode !== 'ignore') array.push(item);
        visit('returned');
        return 101;
      };
      return array[key];
    },
    set(array, key, value) {
      visit('set ' + key);
      if (key === '2') captured = value;
      array[key] = value;
      visit('stored ' + key);
      return true;
    }
  });
  let stopped = false;
  try {
    check(api[name](receiver, name === 'add' ? 0xffffffff : true) === undefined, 'unit');
  } catch (error) {
    if (error !== token) throw error;
    stopped = true;
  }
  check(rows[0] === alias && rows[1] === alias, 'alias');
  if (captured) {
    check(captured !== alias && Object.getPrototypeOf(captured) === Object.prototype, 'fresh row');
    check(Object.keys(captured).join() === 'tag,active', 'field order');
    const flag = name === 'add_flag';
    check(captured.tag === (flag ? 17 : 0xffffffff) && captured.active === flag, 'payload');
  }
  if (rows.length > 2) check(rows[2] === captured, 'stored identity');
  return {trace, stopped, captured, length: rows.length, tag: data.tag};
}

export function rowAppendChecks(reference, llbc, aeneas) {
  const stats = {histories: 0, cuts: 0, invalid: 0, stricter: 0};
  for (const name of ['add', 'add_flag']) {
    const flag = name === 'add_flag';
    for (const mode of ['builtin','method','ignore','change','shrink']) {
      const run = cut => {
        const expected = observe(reference, name, mode, cut);
        check(expected.stopped === (cut > 0), 'exception site');
        for (const api of [llbc, aeneas])
          check(JSON.stringify(observe(api, name, mode, cut)) === JSON.stringify(expected),
            name + ' ' + mode + ' ' + cut);
        return expected;
      };
      const expected = run(0);
      check(expected.length === (mode === 'ignore' ? 2 : 3) && expected.captured, 'push effects');
      for (let i = 1; i <= expected.trace.length; i++) {
        run(i);
        stats.cuts++;
      }
      stats.histories++;
    }
    for (const api of [reference, llbc, aeneas]) {
      const list = [];
      api[name](list, flag ? false : -0);
      api[name](list, flag ? false : -0);
      check(list.length === 2 && list[0] !== list[1] && list[0].active === false &&
        Object.is(list[0].tag, flag ? 17 : -0), 'fresh calls and signed zero');
    }
    for (const [make, arg, Type, message] of [
      [() => [null], flag ? true : 1, TypeError, 'Invalid Rust value'],
      [() => [{tag: 3, active: 1}], flag ? false : 1, TypeError, 'Invalid Rust value'],
      [() => [Object.create({tag: 4, active: true})], NaN, TypeError, 'Invalid Rust value'],
      ...((flag ? [0, 1, null] : [-1, 2**32, 1.25]).map(arg =>
        [() => [], arg, flag ? TypeError : RangeError, flag ? 'Expected a Rust bool' : 'Expected a Rust u32']))
    ]) {
      for (const api of [reference, llbc, aeneas]) {
        const list = make(), length = list.length;
        let thrown;
        Object.defineProperty(list, 'push', {get(){ throw Error('early push'); }});
        try { api[name](list, arg); } catch (e) { thrown = e; }
        check(thrown instanceof Type && thrown.message === message && list.length === length, 'boundary order');
      }
      stats.invalid++;
    }
    // A changing invalid first read satisfies the old guard's integer-only
    // first test. Keep the stronger full-width validation explicit.
    for (const api of [reference, llbc, aeneas]) {
      let seen = 0, thrown;
      const rows = [{get tag(){ return ++seen === 1 ? -1 : 7; }, active: true}];
      try { api[name](rows, flag ? true : 1); } catch (e) { thrown = e; }
      if (api === reference) check(!thrown && seen === 3 && rows.length === 2, 'legacy getter');
      else check(thrown instanceof TypeError && thrown.message === 'Invalid Rust value' &&
        seen === 1 && rows.length === 1, 'strict getter');
    }
    stats.stricter++;
  }
  return stats;
}
