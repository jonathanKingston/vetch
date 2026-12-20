// Shared Node/Chromium differential for actual constructor outputs.
const max = 0xffffffff;
const words = [0, 1, 2, 37, 0x80000000, max];
export const names = ['shape'];
export const inputs = words.flatMap(kind => words.flatMap(a => words.map(b => [kind, a, b])));

function expect(actual, expected) {
  if (Object.getPrototypeOf(actual) !== Object.prototype ||
      Reflect.ownKeys(actual).join() !== Object.keys(expected).join() ||
      Object.keys(expected).some(k => !Object.is(actual[k], expected[k])))
    throw Error('wrong enum result ' + JSON.stringify({actual, expected}));
}

function compare(api, native, name, rows, zero, wrong) {
  const fn = api[name];
  if (Reflect.ownKeys(api).filter(k => typeof k === 'string').join() !== name)
    throw Error('unexpected payload exports');
  const outputs = native.trimEnd().split('\n').map(line => JSON.parse(line));
  if (outputs.length !== rows.length) throw Error('incomplete native payload rows');
  for (const [i, args] of rows.entries()) {
    const before = fn(...args);
    expect(before, outputs[i]);
    before.$tag = 'changed';
    const after = fn(...args);
    if (after === before) throw Error('enum result was reused');
    expect(after, outputs[i]);
  }
  for (const [args, expected] of zero) expect(fn(...args), expected);
  for (const [args, type] of wrong) {
    try { fn(...args); } catch (e) {
      if (type === 'u32' && e.constructor === RangeError && e.message === 'Expected a Rust u32') continue;
      if (type === 'bool' && e.constructor === TypeError && e.message === 'Expected a Rust bool') continue;
      throw e;
    }
    throw Error('accepted invalid payload argument');
  }
  return {valid: rows.length, signedZero: zero.length, invalid: wrong.length};
}

const invalid = [-1, 2**32, 1.5, NaN, Infinity, '0', false, 0n, null, undefined, {}, []];
export const expected = {valid: 216, signedZero: 3, invalid: 36};
export function check(api, native) {
  return compare(api, native, 'shape', inputs, [
    [[-0,-0,max], {$tag:'Circle',_0:-0}],
    [[1,-0,0], {$tag:'Rect',w:-0,h:0}],
    [[1,0,-0], {$tag:'Rect',w:0,h:-0}],
  ], invalid.flatMap(x => [[[x,2,3],'u32'], [[2,x,3],'u32'], [[0,1,x],'u32']]));
}

export const either = {
  names: ['either'],
  inputs: words.flatMap(n => [[n, false], [n, true]]),
  expected: {valid: 12, signedZero: 1, invalid: 21},
  check(api, native) {
    return compare(api, native, 'either', either.inputs, [[[-0,true], {$tag:'One',_0:-0}]], [
      ...invalid.map(x => [[x,false],'u32']),
      ...[0,1,0n,'true',undefined,null,{},[],Object(false)].map(b => [[1,b],'bool']),
    ]);
  },
};
