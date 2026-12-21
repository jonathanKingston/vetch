// Replay the original two-option Rust match through the Node and browser ABIs.
export const names = ['either'];

function same(value, expected) {
  if (!Object.is(value, expected)) throw Error('nested Option value or observation order');
}

function invalid(call) {
  try { call(); } catch (e) {
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return;
    throw e;
  }
  throw Error('malformed Option accepted');
}

function history(fn, mode, stop, expected) {
  const seen = [], sentinel = {};
  const mark = observation => {
    seen.push(observation);
    if (seen.length === stop) throw sentinel;
  };
  function box(name, sequence) {
    let next = 0;
    return new Proxy({value: false}, {
      getOwnPropertyDescriptor(target, key) {
        mark(name + '.own.' + String(key));
        return Reflect.getOwnPropertyDescriptor(target, key);
      },
      get(_, key) {
        mark(name + '.get.' + String(key));
        return sequence[next++];
      },
    });
  }
  const x = mode === 'none' ? null : box('x', [true, false, true]);
  const y = mode === 'alias' ? x : box('y', [false, true]);
  let result, error;
  try { result = fn(x, y); } catch (e) { error = e; }
  same(seen.join(' '), expected.slice(0, stop).join(' '));
  if (stop <= expected.length) same(error, sentinel);
  else {
    if (error) throw error;
    same(result, mode !== 'first');
  }
}

export function check({either}, rows) {
  const values = [null, Object.freeze({value: false}), Object.freeze({value: true})];
  const expected = rows.trim().split('\n');
  let valid = 0, malformed = 0, histories = 0, cuts = 0;
  for (const x of values) for (const y of values) {
    same(String(either(x, y)), expected[valid++]);
  }
  same(expected.length, valid);
  for (const bad of [undefined, true, 0, [], {}, Object.create({value: true}),
                     {value: 0}, {value: null}, {value: 'true'}, {value: 1n}]) {
    invalid(() => either(bad, null));
    // Both arguments must be validated even when the first one is present.
    invalid(() => either(values[1], bad));
    malformed += 2;
  }
  for (const [mode, sequence] of [
    ['first', 'x.own.value x.get.value y.own.value y.get.value x.get.value'],
    ['alias', 'x.own.value x.get.value x.own.value x.get.value x.get.value'],
    ['none', 'y.own.value y.get.value y.get.value'],
  ]) {
    const trace = sequence.split(' ');
    for (let stop = 1; stop <= trace.length; ++stop) {
      history(either, mode, stop, trace);
      cuts++;
    }
    history(either, mode, trace.length + 1, trace);
    histories++;
  }
  let reads = 0;
  const input = {get value() {
    if (++reads === 2) same(either(null, values[2]), true);
    return false;
  }};
  same(either(input, values[2]), false);
  same(reads, 2);
  return {valid, malformed, histories: histories + 1, cuts};
}

// The old emitter trusts a projection that changed type after validation.
// Both checked routes explicitly refuse the same late malformed value.
export function lateInvalid({either}, legacy) {
  for (const mode of ['first', 'alias', 'none']) {
    let reads = 0;
    const final = mode === 'alias' ? 3 : 2;
    const value = {get value() { return ++reads === final ? 0 : true; }};
    const call = () => either(mode === 'none' ? null : value, mode === 'first' ? null : value);
    if (legacy) same(call(), 0);
    else invalid(call);
    same(reads, final);
  }
}
