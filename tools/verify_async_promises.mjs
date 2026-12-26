// Deterministic host-boundary checks on a real emitted Receiver kernel.
// Live HTTP stream teardown is checked separately in Chromium.
import assert from "node:assert/strict";
import { setTimeout as wait } from "node:timers/promises";
import { pathToFileURL } from "node:url";
import { fromPromise, afterTimer, fetchLength } from "../examples/async-proof-spike/browser.mjs";

const kernel = await import(pathToFileURL(process.argv[2]));
const renamed = Object.fromEntries(Object.entries(kernel).map(([name, value]) =>
  [name.replace(/^controlled/, "read"), value]));
assert.equal(await fromPromise(renamed, () => 41, "read").result, 42);
assert.equal(await afterTimer(renamed, 0, 41, "read").result, 42);
assert.throws(() => fromPromise(renamed, () => assert.fail("unknown operation started")), TypeError);
// A permanently pending unit task has no receiver. Do not start an operation
// with no registration to deliver it to.
const parked = { idle_step: () => 1, idle_wake: () => false };
assert.throws(() => fromPromise(parked, () => assert.fail("missing receiver"), "idle"), TypeError);
function released(handle, phase) {
  assert.equal(handle.phase, phase);
  assert.deepEqual(handle.lifecycle, { frameDrops: 1, suspensionStarts: 1, suspensionDrops: 1 });
  assert.equal(handle.cancel(), false);
}

// A signal must not run a continuation until its wake has been queued.
for (const cancel of [true, false]) {
  const source = Promise.withResolvers();
  let evaluated = 0, wakes = 0, aborts = 0;
  let abortReason;
  const observed = {
    ...kernel,
    controlled_wake(phase, event) {
      const wake = kernel.controlled_wake(phase, event);
      if (wake) wakes++;
      return wake;
    },
    controlled(value) {
      evaluated++;
      return kernel.controlled(value);
    },
  };
  const handle = fromPromise(observed, signal => {
    signal.addEventListener("abort", () => {
      aborts++;
      abortReason = signal.reason;
    }, { once: true });
    return source.promise;
  });
  assert.equal(handle.phase, 1);
  source.resolve(0xffffffff);
  await Promise.resolve();
  assert.equal(handle.phase, 4);
  assert.equal(wakes, 1);
  assert.equal(evaluated, 0);
  if (cancel) {
    assert.equal(handle.cancel(), true);
    assert.equal(abortReason.name, "AbortError");
    await assert.rejects(handle.result, reason => reason === abortReason);
    released(handle, 3);
    assert.equal(aborts, 1);
    assert.equal(evaluated, 0);
  } else {
    assert.equal(await handle.result, 0);
    released(handle, 2);
    assert.equal(aborts, 0);
    assert.equal(evaluated, 1);
  }
}

// A kernel error during cancellation takes priority over the default
// AbortError. Both the operation and its caller see the same failure.
const dropFailure = Error("receiver drop failed");
let operationSignal;
const failingDrop = fromPromise({
  ...kernel,
  controlled_step(phase, event) {
    if (event === 2) throw dropFailure;
    return kernel.controlled_step(phase, event);
  },
}, signal => {
  operationSignal = signal;
  return new Promise(() => {});
});
assert.equal(failingDrop.cancel(), true);
assert.equal(operationSignal.reason, dropFailure);
await assert.rejects(failingDrop.result, reason => reason === dropFailure);
released(failingDrop, 3);

for (const input of [-1, 0x100000000, 1.5, NaN, Infinity, 10n, "5", null, undefined]) {
  const invalid = fromPromise(kernel, async () => input);
  await assert.rejects(invalid.result, RangeError);
  released(invalid, 3);
}
const error = Error("host failure");
for (const start of [
  () => { throw error; },
  () => Promise.reject(error),
  () => ({ get then() { throw error; } }),
  () => ({ then() { throw error; } }),
]) {
  const rejected = fromPromise(kernel, start);
  await assert.rejects(rejected.result, cause => cause === error);
  released(rejected, 3);
}
// A fail-fast group need not wait for its remaining host operations.
// A listener on the supplied signal must be able to stop the sibling.
for (const kind of ["throw", "reject", "undefined", "invalid"]) {
  let active, sibling;
  const failed = fromPromise(kernel, signal => {
    active = signal;
    sibling = wait(60000, 0, { signal, ref: false }).catch(reason => reason);
    if (kind === "throw") throw error;
    if (kind === "invalid") return -1;
    const rejected = Promise.reject(kind === "undefined" ? undefined : error);
    return Promise.all([sibling, rejected]).then(() => 0);
  });
  const cause = await failed.result.then(() => assert.fail("expected failure"), reason => reason);
  if (kind === "invalid") assert(cause instanceof RangeError);
  else assert.equal(cause, kind === "undefined" ? undefined : error);
  released(failed, 3);
  assert.equal(active.aborted, true);
  if (kind === "undefined") assert.equal(active.reason.name, "AbortError");
  else assert.equal(active.reason, cause);
  const stopped = await sibling;
  assert.equal(stopped.name, "AbortError");
  assert.equal(stopped.cause, active.reason);
}
const once = fromPromise(kernel, () => ({
  then(resolve, reject) { resolve(41); reject(error); resolve(99); throw error; },
}));
assert.equal(await once.result, 42);
released(once, 2);

// Promise.resolve may return the original native promise. Even if it has
// an own then method, its actual rejection still needs a handler.
const decorated = Promise.reject(error);
decorated.then = () => { throw Error("Used the instance's then method"); };
const observed = fromPromise(kernel, () => decorated);
await assert.rejects(observed.result, cause => cause === error);
released(observed, 3);

// Cancellation during a kernel call must not settle the handle while the
// driver still owns a live frame. A caught refusal permits normal progress.
for (const caught of [false, true]) {
  const operation = fromPromise({
    ...kernel,
    controlled_wake(phase, event) {
      if (event === 1) {
        if (caught) assert.throws(() => operation.cancel(), /Reentrant/);
        else operation.cancel();
      }
      return kernel.controlled_wake(phase, event);
    },
  }, () => 41);
  if (caught) assert.equal(await operation.result, 42);
  else await assert.rejects(operation.result, /Reentrant/);
  released(operation, caught ? 2 : 3);
}

const url = new URL("data:text/plain,abc");
Object.defineProperty(url, "signal", { get() { throw Error("Unexpected URL.signal read"); } });
assert.equal(await fetchLength(kernel, url).result, 4);
const input = new Request(url, { signal: AbortSignal.abort(error) });
const refused = fetchLength(kernel, input);
await assert.rejects(refused.result, cause => cause === error);
released(refused, 3);

// A pre-aborted request transfers its body before the operation sees the
// signal. The source must be released once even if cleanup fails or stalls.
for (const cleanup of ["resolve", "throw", "pending"]) {
  const calls = [];
  const upload = new Request(url, {
    method: "POST", duplex: "half", signal: AbortSignal.abort(error),
    body: new ReadableStream({
      cancel(reason) {
        calls.push(reason);
        if (cleanup === "throw") throw Error("upload cleanup failed");
        if (cleanup === "pending") return new Promise(() => {});
      },
    }),
  });
  const stopped = fetchLength(kernel, upload);
  await assert.rejects(stopped.result, cause => cause === error);
  released(stopped, 3);
  await new Promise(setImmediate);
  assert.equal(calls.length, 1);
  assert.equal(calls[0], error);
}

const owned = new Request(url);
const stopped = fetchLength(kernel, owned);
assert(stopped.cancel());
await assert.rejects(stopped.result, { name: "AbortError" });
assert.equal(owned.signal.aborted, false);
released(stopped, 3);

// Node 24 can deliver the local headers before a body reader is attached.
// Exercise both cancellation sources in that interval on real responses.
const objectURL = URL.createObjectURL(new Blob([new Uint8Array(131072), "é"]));
try {
  for (const [source, length] of [[url, 3], [objectURL, 131074]]) {
    const read = fetchLength(kernel, source);
    assert.equal(await read.result, length + 1);
    released(read, 2);
    for (const caller of [false, true]) {
      const controller = new AbortController();
      const pending = fetchLength(kernel, new Request(source, { signal: controller.signal }));
      await Promise.resolve();
      await Promise.resolve();
      if (caller) controller.abort(error);
      else assert(pending.cancel());
      await assert.rejects(pending.result, cause => caller ? cause === error : cause.name === "AbortError");
      assert.equal(controller.signal.aborted, caller);
      released(pending, 3);
    }
  }
} finally {
  URL.revokeObjectURL(objectURL);
}

// Exercise controlled stream disposal without using the network.
const nativeFetch = globalThis.fetch;
try {
  // A failed HTTP response can carry a body. Finish disposing of it before
  // reporting the status, but let explicit cancellation win in the meantime.
  for (const cancel of [false, true]) {
    const cleanup = Promise.withResolvers();
    const trace = [];
    globalThis.fetch = async (_, { signal }) => {
      signal.addEventListener("abort", () => trace.push(["abort", request.phase]), { once: true });
      return new Response(new ReadableStream({
        cancel() { trace.push("dispose"); return cleanup.promise; },
      }), { status: 503 });
    };
    const request = fetchLength(kernel, "https://example.invalid/");
    const outcome = request.result.catch(error => { trace.push("reject"); return error; });
    await new Promise(setImmediate);
    assert.deepEqual(trace, ["dispose"]);
    assert.equal(request.phase, 1);
    if (cancel) assert(request.cancel());
    else cleanup.resolve();
    const failure = await outcome;
    if (cancel) {
      assert.equal(failure.name, "AbortError");
      cleanup.resolve();
      await new Promise(setImmediate);
    } else assert.equal(failure.message, "HTTP 503");
    assert.deepEqual(trace, ["dispose", ["abort", 3], "reject"]);
    released(request, 3);
  }

  // Cancellation must also stop a pending read before the first byte.
  const started = Promise.withResolvers(), disposed = Promise.withResolvers();
  globalThis.fetch = async () => new Response(new ReadableStream({
    pull() { started.resolve(); },
    cancel(reason) { disposed.resolve(reason); },
  }, { highWaterMark: 0 }));
  const read = fetchLength(kernel, url);
  await started.promise;
  assert(read.cancel());
  const reason = await disposed.promise;
  assert.equal(reason.name, "AbortError");
  await assert.rejects(read.result, cause => cause === reason);
  released(read, 3);
} finally {
  globalThis.fetch = nativeFetch;
}

const late = Promise.withResolvers();
const abandoned = fromPromise(kernel, () => late.promise);
assert(abandoned.cancel());
late.reject(error);
await assert.rejects(abandoned.result, { name: "AbortError" });
released(abandoned, 3);

// The host may wrap the signal. A shadowed getter must not strand a
// released frame with a result that never settles.
let actualReason;
const wrapped = fromPromise(kernel, signal => {
  signal.addEventListener("abort", () => {
    actualReason = signal.reason;
    Object.defineProperty(signal, "reason", { get() { throw error; } });
  });
  return new Promise(() => {});
});
assert(wrapped.cancel());
assert.equal(actualReason.name, "AbortError");
await assert.rejects(wrapped.result, reason => reason === actualReason);
released(wrapped, 3);

// Some runtimes store the abort state on the public signal. If freezing
// it prevents notification, propagate the runtime failure to the result.
const frozen = fromPromise(kernel, signal => {
  Object.freeze(signal);
  return new Promise(() => {});
});
assert(frozen.cancel());
await assert.rejects(frozen.result, reason => reason instanceof TypeError || reason.name === "AbortError");
released(frozen, 3);

// A failure to notify the signal cannot overwrite the operation's error.
const refusedAbort = fromPromise(kernel, signal => {
  Object.freeze(signal);
  return Promise.reject(error);
});
await assert.rejects(refusedAbort.result, cause => cause === error);
released(refusedAbort, 3);

const first = Promise.withResolvers();
const second = Promise.withResolvers();
const a = fromPromise(kernel, () => first.promise);
const b = fromPromise(kernel, () => second.promise);
second.resolve(100);
assert.equal(await b.result, 101);
assert.equal(a.phase, 1);
first.resolve(12);
assert.equal(await a.result, 13);
released(a, 2);
released(b, 2);

assert.throws(() => afterTimer(kernel, -1, 0), RangeError);
let thenReads = 0;
const disguised = { get then() { thenReads++; return resolve => resolve(41); } };
for (const input of [-1, 2 ** 32, 1.5, NaN, "5", 10n, Promise.resolve(41), disguised]) {
  const invalid = afterTimer(kernel, 0, input);
  await assert.rejects(invalid.result, RangeError);
  released(invalid, 3);
}
assert.equal(thenReads, 0);
const timer = afterTimer(kernel, 0, 41);
assert.equal(await timer.result, 42);
released(timer, 2);
const cancelled = afterTimer(kernel, 10000, 41);
assert(cancelled.cancel());
await assert.rejects(cancelled.result, { name: "AbortError" });
released(cancelled, 3);
console.log("Shared promise and timer continuations, queued cancellation and task isolation passed.");
