// Native equality alone cannot detect shared storage or boundary coercion.
import assert from "node:assert/strict";

export function checkRecordValues(api, samples, expected, label) {
  for (const [i, [n, enabled]] of samples.entries()) {
    if (expected[i] === "panic") continue;
    const r = api.snapshot(n, enabled);
    assert.notEqual(r.before, r.alias, label);
    r.before.count = 123;
    assert.equal(r.alias.count, n, label);
    assert.equal(r.after.count, n + 1, label);
    assert.equal(api.snapshot(n, enabled).before.count, n, label);
  }
  assert.deepEqual(api.empty(), {}, label);
  assert.notEqual(api.empty(), api.empty(), label);
  assert(Object.is(api.snapshot(-0, true).before.count, -0), label);
  let touched = 0;
  const hostile = { valueOf() { touched++; return 1; } };
  assert.throws(() => api.snapshot(hostile, true), RangeError, label);
  assert.throws(() => api.snapshot(1, hostile), TypeError, label);
  assert.throws(() => api.snapshot(0xffffffff, hostile), TypeError, label);
  assert.equal(touched, 0, label);
}
