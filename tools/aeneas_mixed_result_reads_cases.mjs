// Reuse the full-width index, shrinking length and invalid selector histories.
import {live} from './aeneas_mixed_reads_cases.mjs';

export const names = ['flag', 'at'];
const max = 0xffffffff;

function same(actual, expected) {
  if (!Object.is(actual, expected)) throw Error('Mixed reads got ' + String(actual) + ', expected ' + String(expected));
}

function fails(fn, type, message) {
  try { fn(); } catch (e) {
    same(e.constructor, type);
    same(e.message, message);
    return;
  }
  throw Error('Missing failure');
}

// A Result getter and a vector getter can enter each other's export. Pin
// the successful history first, then throw at every observable operation.
function history(api, mode, cut = 0) {
  const trace = [], token = {};
  function step(site) {
    trace.push(site);
    if (trace.length === cut) throw token;
  }
  const vector = mode === 'vector';
  const target = vector ? [3] : {ok: 3};
  let reads = 0;
  const x = new Proxy(target, {
    ownKeys(t) { step('keys'); return Reflect.ownKeys(t); },
    getOwnPropertyDescriptor(t, k) { step('own ' + k); return Reflect.getOwnPropertyDescriptor(t, k); },
    get(t, k) {
      step(k);
      if (vector && k === 'length' && ++reads === 3) {
        t[0] = api.flag({ok: t[0]}, 4);
      } else if (!vector && k === 'ok' && ++reads === 3) {
        const prior = t.ok;
        if (mode === 'flip') {
          delete t.ok;
          t.err = true;
        } else {
          t.ok = api.at([8], 0);
        }
        return prior;
      }
      return t[k];
    },
  });
  const seen = vector ? ['length', '0', 'length', 'length', '0']
    : ['keys', 'own ok', 'own ok', 'ok', 'ok', 'ok', 'own ok', ...(mode === 'flip' ? [] : ['ok'])];
  let value;
  try { value = vector ? api.at(x, 0) : api.flag(x, 2); } catch (e) {
    if (!cut || e !== token) throw e;
    value = token;
  }
  same(value, cut ? token : vector ? 7 : mode === 'flip' ? 2 : 10);
  same(trace.join('/'), seen.slice(0, cut || seen.length).join('/'));
  return seen.length;
}

export function check(api, native) {
  const rows = native.trim().split('\n');
  let valid = 0, panics = 0, invalid = 0, histories = 0, cuts = 0;
  function compare(fn) {
    const row = rows[valid++];
    if (row === 'panic') {
      fails(fn, Error, 'Rust panic');
      panics++;
    } else same(fn(), Number(row));
  }
  for (const v of [[], [4], [max, 0], [5, 8, 13]])
    for (const i of [0, 1, 2, max]) compare(() => api.at(v, i));
  for (const k of [0, 2, max]) {
    for (const n of [0, 1, 17, max]) compare(() => api.flag({ok: n}, k));
    for (const b of [false, true]) compare(() => api.flag({err: b}, k));
  }
  same(rows.length, valid);
  for (const bad of [1n, null, -1, 2.5, max + 1, {valueOf() { throw Error('coercion'); }}]) {
    fails(() => api.flag({ok: bad}, bad), TypeError, 'Invalid Rust value');
    fails(() => api.at([bad], bad), TypeError, 'Invalid Rust value');
    fails(() => api.flag({err: false}, bad), RangeError, 'Expected a Rust u32');
    fails(() => api.at([], bad), RangeError, 'Expected a Rust u32');
    invalid += 4;
  }
  for (const bad of [null, [], {}, Object.create({ok: 1}), {ok: 1, err: true}, {err: 0}]) {
    fails(() => api.flag(bad, 0), TypeError, 'Invalid Rust value');
    invalid++;
  }
  for (const run of [
    ...['read', 'shrink', 'invalid'].map(mode => cut => live(api.at, mode, cut)),
    ...['vector', 'flip', 'result'].map(mode => cut => history(api, mode, cut)),
  ]) {
    const count = run();
    histories++;
    for (let cut = 1; cut <= count; cut++) {
      run(cut);
      cuts++;
    }
  }
  same(api.at([-0], -0), -0);
  same(api.flag({err: false}, -0), -0);
  return {valid, panics, invalid, histories, cuts, signedZero: 2};
}

export const expected = {valid: 34, panics: 14, invalid: 30, histories: 6, cuts: 32, signedZero: 2};
