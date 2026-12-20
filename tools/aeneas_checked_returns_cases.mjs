// The comparison uses the same Rust inputs and native rows in Node and Chromium.
export const names = ['opt_plus', 'checked_signed', 'div', 'plus'];
const signed = [-2147483648, -306783379, -306783378, -3, -1, 0, 1, 3, 306783378, 306783379, 2147483647];
const unsigned = [-0, 0, 1, 4294967292, 4294967293, 4294967294, 4294967295];

export function samples() {
  return [
    ...unsigned.map(x => ['opt_plus', x]),
    ...signed.map(x => ['checked_signed', x]),
    ...signed.flatMap(x => signed.map(y => ['div', x, y])),
    ...unsigned.map(x => ['plus', x]),
  ];
}

export function check(api, native) {
  const rows = samples();
  const answers = native.trim().split('\n');
  if (answers.length !== rows.length) throw Error('incomplete native Option rows');
  const seen = new Set();
  const result = {valid: 0, none: 0, some: 0, panics: 0, invalid: 0};
  for (const [i, [name, ...args]] of rows.entries()) {
    const answer = answers[i];
    if (name === 'plus' && args[0] === 4294967295) {
      if (answer !== 'panic') throw Error('missing native overflow');
      try { api[name](...args); } catch (e) {
        if (e.constructor !== Error || e.message !== 'Rust panic') throw e;
        result.panics++;
        result.valid++;
        continue;
      }
      throw Error('ordinary addition lost its overflow');
    }
    const actual = api[name](...args);
    if (answer === 'none') {
      if (name === 'plus' || actual !== null) throw Error('expected null for None ' + i);
      result.none++;
    } else {
      if (!/^-?\d+$/.test(answer)) throw Error('invalid native row ' + i);
      if (name === 'plus') {
        if (!Object.is(actual, Number(answer))) throw Error('plain scalar mismatch');
      } else {
        if (actual === null || typeof actual !== 'object' || Object.getPrototypeOf(actual) !== Object.prototype ||
            Reflect.ownKeys(actual).length !== 1 || !Object.hasOwn(actual, 'value') ||
            !Object.is(actual.value, Number(answer)) || seen.has(actual)) throw Error('expected fresh Some ' + i);
        seen.add(actual);
        actual.value = 42;
        result.some++;
      }
    }
    result.valid++;
  }
  for (const name of names) {
    const i32 = name === 'div' || name === 'checked_signed';
    const width = i32 ? 'i32' : 'u32';
    const invalid = i32 ? [-2147483649, 2147483648, -0] : [-1, 4294967296];
    const args = name === 'div' ? [1, 1] : [1];
    for (let slot = 0; slot < args.length; slot++) {
      for (const bad of [...invalid, 0.5, Infinity, NaN, '2', true, null, undefined, 1n,
        {valueOf() { throw Error('unexpected coercion'); }}]) {
        const input = args.slice();
        input[slot] = bad;
        try { api[name](...input); } catch (e) {
          if (!(e instanceof RangeError) || e.message !== 'Expected a Rust ' + width) throw e;
          result.invalid++;
          continue;
        }
        throw Error('invalid ' + width + ' admitted');
      }
    }
  }
  return result;
}
