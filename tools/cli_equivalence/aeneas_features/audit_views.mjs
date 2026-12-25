import assert from 'node:assert/strict';
import {checkByteIndex} from '../../byte_index_cases.mjs';
import {checkGuardReads} from '../byte_reads.mjs';

export function sliceMode(stem, names, target) {
  const reads = names.filter(name => ['guard_order', 'other_slice', 'read_byte'].includes(name)
    && (stem === 'module' || name === stem));
  if (!reads.length) return {emit: [], export: [], helpers: []};
  const loops = reads.filter(name => name !== 'read_byte');
  return {emit: ['--bounded-byte-slices64'], export: target.flags, source: target.artifacts,
    header: target.header, helpers: loops.map(name => name + '_loop')};
}

function trace(fn, alias, lengths, stop) {
  const events = [];
  const sentinel = {};
  function log(e) {
    events.push(e);
    if (events.length === stop) throw sentinel;
    assert(events.length <= 14);
  }
  function view(name) {
    let index = 0;
    return new Proxy(Uint8Array.of(8, 10), {
      get(array, key) {
        log([name, key]);
        if (key === 'length') return lengths[Math.min(index++, lengths.length - 1)];
        return Reflect.get(array, key, array);
      }
    });
  }
  const first = view('first');
  try {
    return {events, result: fn(first, alias ? first : view('second'))};
  } catch (e) {
    if (e === sentinel) return {events, sentinel: true};
    assert.equal(e.constructor, Error);
    assert.equal(e.message, 'Rust panic');
    return {events, panic: true};
  }
}

export function checkViews(original, candidate) {
  const result = {index: 0, guards: 0, histories: 0, injected: 0};
  if (original.read_byte) result.index = checkByteIndex(candidate.read_byte, original.read_byte, assert);
  if (original.guard_order) result.guards = checkGuardReads(original, candidate);
  if (!original.other_slice) return result;
  for (const alias of [false, true]) for (const lengths of [[2], [2, 0], [2, 2, 0], [2, 2, 2, 0]]) {
    const compare = stop => {
      const expected = trace(original.other_slice, alias, lengths, stop);
      assert.deepEqual(trace(candidate.other_slice, alias, lengths, stop), expected);
      return expected;
    };
    const baseline = compare();
    result.histories++;
    for (let i = 1; i <= baseline.events.length; i++) {
      assert.deepEqual(compare(i), {events: baseline.events.slice(0, i), sentinel: true});
      result.injected++;
    }
  }
  return result;
}
