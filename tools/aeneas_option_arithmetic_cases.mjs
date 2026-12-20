// A single read in the Some arm feeds both operands after boundary validation.
export const names = ['double'];

function same(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('unexpected Option arithmetic result');
}

function throws(call, kind, message) {
  try { call(); } catch (e) {
    if (e.constructor === kind && e.message === message) return;
    throw e;
  }
  throw Error('missing Option arithmetic failure');
}

function checkSome(fn, input, expected) {
  const result = fn(input);
  same(result === input, false);
  same(Object.getPrototypeOf(result), Object.prototype);
  same(Reflect.ownKeys(result).join(','), 'value');
  same(result.value, expected);
  return result;
}

function history(fn, cut) {
  let reads = 0;
  const events = [], marker = {};
  function observe(op) {
    events.push(op);
    if (events.length === cut) throw marker;
  }
  const live = new Proxy({value: 0}, {
    getOwnPropertyDescriptor(target, key) {
      observe('own:' + String(key));
      return Reflect.getOwnPropertyDescriptor(target, key);
    },
    get(_, key) {
      observe('get:' + String(key));
      return ++reads;
    },
  });
  let thrown = false;
  try { checkSome(fn, live, 8); } catch (e) {
    if (e !== marker) throw e;
    thrown = true;
  }
  same(thrown, cut !== 0);
  const schedule = ['own:value', ...Array(4).fill('get:value')];
  same(events.join(','), schedule.slice(0, cut || schedule.length).join(','));
}

export function check({double}, native) {
  let valid = 0, panics = 0, malformed = 0;
  const seen = [];
  for (const line of native.trim().split('\n')) {
    const [tag, want] = line.split(' ');
    seen.push(tag);
    if (tag === 'none') {
      same(want, 'none');
      same(double(null), null);
      valid++;
      continue;
    }
    const input = Object.freeze({value: Number(tag), extra: 1});
    if (want === 'panic') {
      throws(() => double(input), Error, 'Rust panic');
      panics++;
    } else {
      const a = checkSome(double, input, Number(want));
      same(checkSome(double, input, Number(want)) === a, false);
      valid++;
    }
  }
  same(seen.join(','), 'none,0,1,7,2147483647,2147483648,4294967295');
  same(valid, 5);
  same(panics, 2);
  checkSome(double, {value: -0}, -0);
  for (const input of [0, undefined, {}, [], Object.create({value: 1}),
    ...[null, true, -1, 0.5, 2 ** 32, NaN, Infinity, 1n, '1'].map(value => ({value}))]) {
    throws(() => double(input), TypeError, 'Invalid Rust value');
    malformed++;
  }
  for (let cut = 0; cut <= 5; cut++) history(double, cut);
  return {valid, panics, malformed, histories: 6};
}

// The reference trusts the fourth read even when it ceases to be a u32.
// Preserve the shared boundary's stricter checks and record this difference.
export function lateInvalid({double}, reference) {
  for (const value of [-1, undefined, 2 ** 32]) {
    let reads = 0;
    const live = {get value() { return ++reads === 4 ? value : 0; }};
    if (!reference) throws(() => double(live), TypeError, 'Invalid Rust value');
    else if (value === 2 ** 32) throws(() => double(live), Error, 'Rust panic');
    else checkSome(double, live, value + value);
    same(reads, 4);
  }
}
