const byteNames = ['bytes_head', 'second', 'large', 'at_max'];
export const names = [...byteNames, 'table_const', 'table_arg'];

function expect(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('byte index mismatch ' + String(actual) + ' / ' + String(expected));
}

function observe(fn, value, token) {
  try { return fn(value); } catch (e) {
    if (token && e === token) return 'thrown';
    if (e.constructor === Error && e.message === 'Rust panic') return 'panic';
    if (e.constructor === TypeError && e.message === 'Expected a Rust byte slice') return 'invalid';
    throw e;
  }
}

// The typed-array boundary observes length once. The Rust index observes
// length again, then reads the element only on the successful path.
function history(fn, index, lengths, expected, failAt) {
  const token = new Error('getter exception');
  const trace = [];
  const value = new Proxy(new Uint8Array(), {
    get(_, key) {
      trace.push(key);
      if (trace.length === failAt) throw token;
      if (key === 'length') return lengths[trace.length - 1];
      expect(key, String(index));
      return 217;
    }
  });
  expect(observe(fn, value, token), failAt ? 'thrown' : expected);
  const schedule = expected === 'invalid' ? ['length'] : expected === 'panic'
    ? ['length', 'length'] : ['length', 'length', String(index)];
  expect(trace.join(','), schedule.slice(0, failAt).join(','));
}

export function check(api, native) {
  const results = native.trim().split('\n');
  let valid = 0, invalid = 0, histories = 0;
  for (const bytes of [[], [0], [255], [0, 255], [255, 1, 2]]) {
    for (const name of byteNames) {
      const expected = results[valid++];
      expect(observe(api[name], new Uint8Array(bytes)), expected === 'panic' ? expected : Number(expected));
    }
  }
  expect(valid, 20);
  expect(api.table_const(), Number(results[valid++]));
  for (const x of [0, 3, 8, 13, 4294967295]) expect(api.table_arg(x), Number(results[valid++]));
  expect(valid, 26);
  expect(results.length, valid);
  for (const [i, name] of byteNames.entries()) {
    const index = [0, 1, 4294967294, 4294967295][i];
    const fn = api[name];
    for (const x of [null, undefined, [], new Uint16Array(1), {length: 1}, 0n]) {
      expect(observe(fn, x), 'invalid');
      invalid++;
    }
    history(fn, index, [4294967296], 'invalid');
    history(fn, index, [4294967295, index], 'panic');
    for (const failAt of [undefined, 1, 2, 3]) history(fn, index, [0, index + 1], 217, failAt);
    histories += 6;
  }
  return {valid, invalid, histories};
}
