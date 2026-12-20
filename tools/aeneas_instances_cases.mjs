// Replayed with the same native rows in Node and Chromium.
export const names = ['repeated'];
export const expected = {valid: 50, panics: 46, invalid: 22, signedZero: 3};

export function check(api, native) {
  if (Object.keys(api).join() !== 'repeated') throw Error('unexpected recursive export surface');
  const rows = new Set();
  let valid = 0, panics = 0, invalid = 0;
  for (const line of native.trim().split('\n')) {
    const [side, times, answer] = JSON.parse(line);
    const key = side + ',' + times;
    if (rows.has(key)) throw Error('duplicate native row ' + key);
    rows.add(key);
    let actual;
    try {
      actual = api.repeated(side, times);
    } catch (error) {
      if (answer !== null || error.constructor !== Error || error.message !== 'Rust panic') throw error;
      panics++;
      continue;
    }
    if (answer === null || !Object.is(actual, answer)) throw Error('wrong recursive result ' + key);
    valid++;
  }
  for (const bad of [-1, 2 ** 32, NaN, Infinity, 0.5, '1', 1n, true, undefined, null, {}]) {
    // times = 0 would skip every method. side = MAX would overflow the first
    // call, so an invalid second argument must be rejected before dispatch.
    for (const args of [[bad, 0], [0xffffffff, bad]]) {
      try {
        api.repeated(...args);
      } catch (error) {
        if (error.constructor !== RangeError || error.message !== 'Expected a Rust u32') throw error;
        invalid++;
        continue;
      }
      throw Error('unchecked recursive argument');
    }
  }
  if (!Object.is(api.repeated(-0, -0), 0) || !Object.is(api.repeated(0xffffffff, -0), 0) ||
      !Object.is(api.repeated(-0, 2), 2)) throw Error('wrong zero at recursive boundary');
  if (valid !== expected.valid || panics !== expected.panics || invalid !== expected.invalid)
    throw Error('incomplete native recursive replay');
  return {valid, panics, invalid, signedZero: 3};
}
