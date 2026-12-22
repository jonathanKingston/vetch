// Only a completed comparison of concrete answers can detect a semantic
// mutation. A diagnostic, missing answer, stuck/fuel result or failed process
// is never an answer from either evaluator.
import assert from 'node:assert/strict';
import { requireProcessSuccess } from './lean_rejection.mjs';

export function checkLean(result, label) {
  requireProcessSuccess(result, label);
  assert.equal(result.stderr, '', label + ': unexpected Lean diagnostic');
  assert.doesNotMatch(result.stdout, /(^|\n)(?:[^\n]*:\d+:\d+: )?error:/, label + ': checking error');
}

function value(v) {
  if (!v || typeof v !== 'object') return false;
  if (Object.hasOwn(v, 'v') && Object.keys(v).length !== 2) return false;
  switch (v.t) {
    case 'num': return Number.isInteger(v.v) || (typeof v.v === 'string' && /^big:-?[0-9]+$/.test(v.v));
    case 'bigint': return typeof v.v === 'string' && /^(0|-?[1-9]\d*)$/.test(v.v);
    case 'bool': return typeof v.v === 'boolean';
    case 'str': return typeof v.v === 'string';
    case 'bytes': return Array.isArray(v.v) && v.v.every(n => Number.isInteger(n) && n >= 0 && n <= 255);
    case 'array': return Array.isArray(v.v) && v.v.every(value);
    case 'record': return Array.isArray(v.v) && v.v.every(pair => Array.isArray(pair) &&
      pair.length === 2 && typeof pair[0] === 'string' && value(pair[1]));
    case 'map': return Array.isArray(v.v) && v.v.every(pair => Array.isArray(pair) &&
      pair.length === 2 && value(pair[0]) && value(pair[1]));
    case 'undef': case 'null': case 'error': case 'deep': case 'weakmap': return Object.keys(v).length === 1;
    default: return false;
  }
}

export function checkAnswer(answer) {
  assert.ok(answer && Object.keys(answer).length === 1 && (
    answer.throw === true || answer.reject === true ||
    answer.fault === 'stuck' || answer.fault === 'fuel' || value(answer.value)
  ), 'invalid JsCore answer');
}

export function checkComparison(run, cases, shipped) {
  assert.equal(run.error, undefined, 'could not run fuzzer');
  assert.equal(run.signal, null, 'fuzzer terminated by signal');
  assert.ok(run.status === 0 || run.status === 1, 'invalid fuzzer exit');
  assert.equal(run.stderr, '', 'unexpected fuzzer diagnostic: ' + run.stderr);
  const record = JSON.parse(run.stdout);
  assert.deepEqual(Object.keys(record).sort(), ['first', 'rejected', 'seed', 'tally']);
  const { seed, rejected, tally, first } = record;
  assert.equal(seed, 11);
  // Keep independent expectations for js_core_fuzz.mjs. A report for the
  // historical 63-refusal, 18-dense corpus cannot attest today's coverage.
  assert.equal(rejected, 100, 'syntax refusal set incomplete');
  assert.ok(Number.isSafeInteger(cases) && cases > 0, 'expected a positive generated case count');
  assert.ok([0, 200, 400].includes(shipped), 'expected 200 cases per optional module');
  // The three throwing map calls run even when neither module is supplied.
  const sizes = { dense: 99, shipped: shipped + 3, generated: cases };
  assert.deepEqual(Object.keys(tally).sort(), Object.keys(sizes).filter(name => sizes[name]).sort());
  let mismatches = 0;
  for (const [name, size] of Object.entries(sizes)) {
    const counts = tally[name] ?? {};
    let total = 0;
    for (const [key, count] of Object.entries(counts)) {
      assert.ok(['agree-value', 'agree-throw', 'mismatch', 'stuck', 'fuel'].includes(key), 'invalid verdict');
      assert.ok(Number.isSafeInteger(count) && count >= 0);
      total += count;
    }
    assert.equal(total, size, name + ': incomplete comparison');
    mismatches += counts.mismatch ?? 0;
  }
  const unmodeled = name => (tally[name]?.stuck ?? 0) + (tally[name]?.fuel ?? 0);
  const incomplete = unmodeled('generated') > Math.max(5, Math.ceil(cases * 0.02)) ||
    unmodeled('shipped') > 0 || tally.dense['agree-value'] !== sizes.dense;
  assert.equal(run.status, mismatches || incomplete ? 1 : 0, 'unexpected fuzzer status for these outcomes');
  if (mismatches) {
    assert.deepEqual(Object.keys(first).sort(), ['batch', 'index', 'node', 'spec']);
    assert.ok(tally[first.batch]?.mismatch > 0 && Number.isInteger(first.index) &&
      first.index >= 0 && first.index < sizes[first.batch], 'missing mismatch example');
    for (const answer of [first.spec, first.node]) {
      checkAnswer(answer);
      assert.ok(answer.throw || answer.value, 'mismatch needs two concrete outcomes');
    }
    assert.notDeepEqual(first.spec, first.node, 'identical outcomes');
  } else {
    assert.equal(first, null);
  }
  return { mismatches, tally, first, inconclusive: !mismatches && run.status !== 0 };
}

// Compare what survived the same lexical block, independently of the
// generator's ordinary call results. An interpreter fault is never visibility.
export function checkScope(run, nodeScope) {
  checkLean(run, 'block-scope probe');
  assert.deepEqual(nodeScope, [7, 'undefined'], 'unexpected Node scope or outer write');
  assert.ok(['undefined\n', 'number\n'].includes(run.stdout), 'invalid scope observation');
  const spec = run.stdout.trim();
  return { node: nodeScope[1], spec, mismatch: spec !== nodeScope[1] };
}
