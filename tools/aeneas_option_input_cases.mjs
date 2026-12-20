// Same retained native stream for Node and Chromium. Validate separately
// from the final payload read, including abrupt completion at each step.
export const names = ['read', 'read_i', 'read_b'];

function expect(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('Option input mismatch ' + String(actual) + ' / ' + String(expected));
}
function invalid(call) {
  try { call(); } catch (e) {
    if (e.constructor === TypeError && e.message === 'Invalid Rust value') return;
    throw e;
  }
  throw Error('malformed Option accepted');
}
function changing(fn, count, stop) {
  const events = [], sentinel = {};
  let reads = 0;
  const mark = kind => {
    events.push(kind);
    if (events.length === stop) throw sentinel;
  };
  const box = new Proxy({value: 0}, {
    getOwnPropertyDescriptor(target, key) {
      mark('own:' + String(key));
      return Reflect.getOwnPropertyDescriptor(target, key);
    },
    get(_, key) {
      mark('get:' + String(key));
      return ++reads;
    },
  });
  let result;
  try { result = fn(box); } catch (e) {
    if (e !== sentinel) throw e;
    result = sentinel;
  }
  expect(result, stop ? sentinel : count);
  const schedule = ['own:value', ...Array(count).fill('get:value')];
  expect(events.join(','), schedule.slice(0, stop || schedule.length).join(','));
}

export function check(api, native) {
  const lines = native.trim().split('\n');
  expect(lines.length, 109);
  let valid = 0, malformed = 0, histories = 0;
  for (const line of lines.filter(row => /^[01] /.test(row))) {
    const [slot, arg, expected] = line.split(/[ \t]/);
    const input = arg === 'none' ? null : Object.freeze({value: Number(arg.slice(5)), extra: true});
    expect(api[names[slot]](input), Number(expected));
    valid++;
  }
  expect(valid, 12);
  for (const line of lines.filter(row => row.startsWith('2 '))) {
    const [, arg, expected] = line.split(/[ \t]/);
    const input = arg === 'none' ? null : Object.freeze({value: arg.slice(5) === 'true'});
    expect(String(api.read_b(input)), expected);
    valid++;
  }
  expect(valid, 15);
  invalid(() => api.read_b({value: 1}));
  malformed++;
  let reads = 0;
  expect(api.read_b({get value() { return ++reads === 1; }}), false);
  expect(reads, 2);
  histories++;
  for (const [name, count, outside] of [['read', 4, [-1, 2 ** 32]], ['read_i', 5, [-2147483649, 2147483648]]]) {
    const fn = api[name];
    for (const bad of [undefined, {}, true, 0, Object.create({value: 1}), ...[...outside, NaN, Infinity, 1n, true, 1.5, '3'].map(value => ({value}))]) {
      invalid(() => fn(bad));
      malformed++;
    }
    for (let at = 0; at <= count + 1; at++) {
      changing(fn, count, at);
      histories++;
    }
    // A nested call may not replace the in-flight wrapper.
    let n = 0;
    expect(fn({get value() {
      if (++n === count) expect(fn({value: 31}), 31);
      return n;
    }}), count);
    expect(n, count);
    histories++;
  }
  invalid(() => api.read_i({value: -0}));
  return {valid, malformed: malformed + 1, histories};
}

// The legacy emitter trusts the final projection. Keep its behavior
// observable without accepting an invalid late value in the shared path.
export function lateInvalid(api, legacy) {
  for (const [fn, count, value] of [[api.read, 4, -1], [api.read, 4, 2 ** 32], [api.read_i, 5, 2147483648]]) {
    let reads = 0;
    const input = {get value() { return ++reads === count ? value : 0; }};
    if (legacy) expect(fn(input), value);
    else invalid(() => fn(input));
    expect(reads, count);
  }
}
