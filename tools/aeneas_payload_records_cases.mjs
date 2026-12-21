// Same native inputs for the public wrapper and its nested payload.
import {inputs} from './aeneas_word_outputs_cases.mjs';
export {inputs};
export const names = ['tag'];
export const expected = {valid: 216, invalid: 36, signedZero: 3};

function same(a, b) {
  if (!Object.is(a, b)) throw Error('payload record mismatch ' + String(a) + ' / ' + String(b));
}
function record(value, row) {
  same(Object.getPrototypeOf(value), Object.prototype);
  same(Reflect.ownKeys(value).join(), Object.keys(row).join());
  for (const [key, item] of Object.entries(row)) {
    if (typeof item === 'object') record(value[key], item);
    else same(value[key], item);
  }
}

export function check(api, native) {
  same(Object.keys(api).join(), 'tag');
  const rows = native.trim().split('\n').map(line => JSON.parse(line));
  same(rows.length, inputs.length);
  for (const [i, args] of inputs.entries()) {
    const before = api.tag(...args);
    record(before, rows[i]);
    const nested = before.shape;
    nested.$tag = 'changed';
    before.id = 0;
    const after = api.tag(...args);
    same(after === before || after.shape === nested, false);
    record(after, rows[i]);
  }
  record(api.tag(-0, 1, -0), {id: -0, shape: {$tag: 'Rect', w: -0, h: -0}});
  record(api.tag(1, -0, -0), {id: 1, shape: {$tag: 'Circle', _0: -0}});
  record(api.tag(-0, 2, 4), {id: -0, shape: {$tag: 'Empty'}});
  let invalid = 0;
  for (const bad of [-1, 2**32, 1.5, NaN, Infinity, '0', false, 0n, null, undefined, {}, []]) {
    for (const args of [[bad, 2, 0], [0, bad, 3], [1, 2, bad]]) {
      try { api.tag(...args); } catch (e) {
        if (e.constructor !== RangeError || e.message !== 'Expected a Rust u32') throw e;
        invalid++;
        continue;
      }
      throw Error('invalid payload record parameter accepted');
    }
  }
  return {valid: inputs.length, invalid, signedZero: 3};
}
