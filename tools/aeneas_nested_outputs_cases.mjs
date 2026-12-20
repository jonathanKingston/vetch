// Exercise the original Rust constructor, including both forms of nested
// fields. The browser imports this same module and the native rows.
import {inputs as triples} from './aeneas_word_outputs_cases.mjs';

export const names = ['event'];
export const inputs = triples.flatMap(args => [[...args, false], [...args, true]]);
export const expected = {valid: 432, invalid: 48, signedZero: 3};

function same(actual, wanted) {
  if (!Object.is(actual, wanted)) throw Error('nested payload mismatch ' + actual + ' vs ' + wanted);
}

function record(actual, wanted) {
  same(Object.getPrototypeOf(actual), Object.prototype);
  same(Reflect.ownKeys(actual).join(), Object.keys(wanted).join());
  for (const [field, value] of Object.entries(wanted)) {
    if (typeof value === 'object') record(actual[field], value);
    else same(actual[field], value);
  }
}

function invalid(call, type, message) {
  try { call(); } catch (error) {
    same(error.constructor, type);
    same(error.message, message);
    return;
  }
  throw Error('invalid nested constructor argument accepted');
}

export function check(api, native) {
  same(Object.keys(api).join(), 'event');
  const rows = native.trimEnd().split('\n').map(line => JSON.parse(line));
  same(rows.length, inputs.length);
  for (const [i, args] of inputs.entries()) {
    const value = api.event(...args);
    record(value, rows[i]);
    const child = value._0 ?? value.light;
    if (child) child.$tag = 'modified';
    value.$tag = 'modified';
    const again = api.event(...args);
    same(again === value, false);
    if (child) same((again._0 ?? again.light) === child, false);
    record(again, rows[i]);
  }
  const zero = [
    [[-0, 0, -0, true], {$tag: 'Draw', _0: {$tag: 'Circle', _0: -0}, _1: true}],
    [[0, 1, -0, false], {$tag: 'Draw', _0: {$tag: 'Rect', w: -0, h: 1}, _1: false}],
    [[1, -0, -0, false], {$tag: 'Signal', light: {$tag: 'Red'}, after: -0}],
  ];
  for (const [args, output] of zero) record(api.event(...args), output);
  let refused = 0;
  for (const bad of [-1, 2**32, 1.5, NaN, Infinity, '0', false, 0n, null, undefined, {}, []]) {
    for (const args of [[bad, 0, 0, 0], [2, bad, 0, true], [1, 0, bad, false]]) {
      invalid(() => api.event(...args), RangeError, 'Expected a Rust u32');
      ++refused;
    }
    invalid(() => api.event(2, 0, 0, bad === false ? 0 : bad), TypeError, 'Expected a Rust bool');
    ++refused;
  }
  return {valid: rows.length, invalid: refused, signedZero: zero.length};
}
