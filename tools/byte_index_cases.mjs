// Byte-slice controls for Node and the browser. No property may be
// observed after the first thrown exception or failed bounds check.
export function checkByteIndex(read, previous, assert) {
  const max = 0xffffffff;
  for (let i = 0; i < 256; i++) {
    const slice = Uint8Array.of(0, i, 0).subarray(1, 2);
    assert.equal(read(slice, 0), i);
    assert.equal(read(slice, -0), i);
    assert.equal(read(slice, -0), previous(slice, -0));
  }
  const panic = e => e.constructor === Error && e.message === 'Rust panic';
  for (const i of [0, 1, max - 1, max]) assert.throws(() => read(new Uint8Array(), i), panic);
  function observe(fn, lengths, offset, fail) {
    const trace = [];
    const marker = {};
    let next = 0;
    function log(key) {
      trace.push(key);
      if (trace.length === fail) throw marker;
    }
    const value = Object.create(Uint8Array.prototype, {
      length: {get() { log('length'); return lengths[next++]; }},
      0: {get() { log(0); return 11; }},
      [max - 1]: {get() { log(max - 1); return 253; }},
      [max]: {get() { log(max); return 254; }},
    });
    try { return {trace, result: fn(value, offset)}; }
    catch (e) {
      if (e === marker) return {trace, thrown: true};
      return {trace, failure: [e.constructor.name, e.message]};
    }
  }
  let n = 0;
  function compare(...args) {
    n++;
    const expected = observe(previous, ...args);
    const actual = observe(read, ...args);
    assert.deepEqual(actual, expected);
    return actual;
  }
  assert.deepEqual(compare([1, 1], 0), {trace: ['length', 'length', 0], result: 11});
  assert.deepEqual(compare([1, 0], 0), {trace: ['length', 'length'], failure: ['Error', 'Rust panic']});
  assert.deepEqual(compare([max, max], max - 1), {trace: ['length', 'length', max - 1], result: 253});
  assert.deepEqual(compare([max, max], max), {trace: ['length', 'length'], failure: ['Error', 'Rust panic']});
  for (const pos of [1, 2, 3]) assert.equal(compare([1, 1], 0, pos).thrown, true);
  for (const invalid of [-1, 0.5, NaN, Infinity, 1n, max + 1, '0', null]) {
    assert.deepEqual(compare([1, 1], invalid), {trace: ['length'], failure: ['RangeError', 'Expected a Rust u32']});
  }
  for (const lengths of [[max + 1], [0, 1], [1, 0n], [1, 1n], [1, NaN], [1, -1], [1, max + 1]]) compare(lengths, 0);
  for (const invalid of [[], new Uint8ClampedArray(), new DataView(new ArrayBuffer(0)), 0, null])
    assert.throws(() => read(invalid, -1), e => e.constructor === TypeError && e.message === 'Expected a Rust byte slice');
  return n;
}
