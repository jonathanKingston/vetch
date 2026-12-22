// Change lengths between public validation, the explicit Rust guard,
// the checked index and later iterations. A thrown getter must survive.
import assert from 'node:assert/strict';
import {join} from 'node:path';
import {hash, moduleAt} from '../../cli_parity/checks.mjs';

const max = 0xffffffff;
const empty = {failure: ['Error', 'Rust panic']};
const badSlice = {failure: ['TypeError', 'Expected a Rust byte slice']};
const cases = {
  bytes_head: [
    [[3, 0], empty],
    [[0, 3], {result: 8}],
    [[max + 1], badSlice]
  ],
  read_if: [
    [[3, 0], {result: 0}, 1],
    [[2, 2, 1], empty, 1],
    [[2, 2, 2], {result: 13}, 1],
    [[max, max], {result: 0}, max],
    [[max + 1], badSlice, NaN]
  ],
  byte_sum: [
    [[3, 0], {result: 0}],
    [[3, 3, 0], empty],
    [[3, 3, 3, 1], {result: 8}],
    [[2, 2, 2, 2, 1], empty],
    [[max, 1, 1, 2, 2, 2], {result: 21}],
    [[max + 1], badSlice]
  ]
};

function history(fn, [lengths, , selector], stop = 0) {
  const marker = {};
  const trace = [];
  let index = 0;
  const view = new Proxy(Uint8Array.of(8, 13, 21), {
    get(array, key) {
      trace.push(String(key));
      if (trace.length === stop) throw marker;
      if (key === 'length') {
        assert(index < lengths.length, 'unexpected length read');
        return lengths[index++];
      }
      return Reflect.get(array, key, array);
    }
  });
  try {
    const result = selector === undefined ? fn(view) : fn(view, selector);
    return {trace, result, index};
  } catch (error) {
    if (error === marker) return {trace, stopped: true};
    assert(error instanceof Error && !(error instanceof assert.AssertionError));
    return {trace, failure: [error.name, error.message], index};
  }
}

export async function liveSlices(report, work) {
  let histories = 0, cuts = 0;
  for (const [id, row] of Object.entries(report.cases)) {
    const [, name, mode] = id.split('/');
    if (!Object.hasOwn(cases, name)) continue;
    const calls = [];
    for (const side of ['oracle', 'candidate']) {
      const path = join(work, 'audit-' + name, mode + '-' + side + '.mjs');
      assert.equal(hash(path), (side === 'oracle' ? row.reference : row.candidate).js);
      calls.push((await moduleAt(path))[name]);
    }
    const [before, after] = calls;
    for (const item of cases[name]) {
      const expected = history(before, item);
      const {trace, index, ...outcome} = expected;
      assert.equal(index, item[0].length, id);
      assert.deepEqual(outcome, item[1], id);
      assert.deepEqual(history(after, item), expected, id);
      histories++;
      for (let i = 1; i <= trace.length; i++) {
        const cut = history(before, item, i);
        assert.deepEqual(cut, {trace: trace.slice(0, i), stopped: true});
        assert.deepEqual(history(after, item, i), cut, id);
        cuts++;
      }
    }
  }
  assert.equal(histories, 56);
  return {histories, cuts};
}
