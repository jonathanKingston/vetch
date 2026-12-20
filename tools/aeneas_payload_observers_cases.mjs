// Native outcomes for the nested match and checked additions in the observer.
import {inputs} from './aeneas_word_outputs_cases.mjs';
export {inputs};
export const names = ['tagged_size'];
export const expected = {valid: 216, panics: 22, invalid: 36, signedZero: 5};

function same(actual, wanted) {
  if (!Object.is(actual, wanted)) throw Error('payload observer mismatch ' + actual + ' / ' + wanted);
}

export function check(api, native) {
  same(Object.keys(api).join(), names.join());
  const rows = native.trimEnd().split('\n');
  same(rows.length, inputs.length);
  const observe = api.tagged_size;
  let panics = 0;
  for (const [i, args] of inputs.entries()) {
    if (rows[i] !== 'panic') {
      same(observe(...args), JSON.parse(rows[i]));
      continue;
    }
    try { observe(...args); } catch (e) {
      if (e.constructor !== Error || e.message !== 'Rust panic') throw e;
      panics++;
      continue;
    }
    throw Error('missed native overflow');
  }
  same(observe(-0, 2, 42), -0);
  same(observe(1, -0, -0), -0);
  same(observe(-0, 1, -0), -0);
  same(observe(-0, 1, 0), 0);
  same(observe(0, 1, -0), 0);
  let invalid = 0;
  for (const bad of [-1, 2**32, 1.5, NaN, Infinity, '0', false, 0n, null, undefined, {}, []]) {
    for (const args of [[bad, 2, 0], [0, bad, 3], [1, 2, bad]]) {
      try { observe(...args); } catch (e) {
        if (e.constructor !== RangeError || e.message !== 'Expected a Rust u32') throw e;
        invalid++;
        continue;
      }
      throw Error('invalid payload observer parameter accepted');
    }
  }
  return {valid: inputs.length, panics, invalid, signedZero: 5};
}
