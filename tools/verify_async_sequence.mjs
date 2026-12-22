// Host scheduling and ownership checks for the emitted sequence.rs kernel.
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
import { fromSequence } from "../examples/async-proof-spike/browser.mjs";
import { createSequence, createTask } from "../examples/async-proof-spike/driver.mjs";

if (process.argv.length !== 3) throw Error("usage: node verify_async_sequence.mjs MODULE.mjs");
const kernel = await import(pathToFileURL(process.argv[2]));
const renamed = Object.fromEntries(Object.entries(kernel).map(([name, value]) =>
  [name.replace(/^sequence/, "pair"), value]));
assert.equal(await fromSequence(renamed, () => 11, () => 31, "pair").result, 42);
assert.throws(() => fromSequence(renamed, () => assert.fail("started early"), () => 0), TypeError);
const silent = { wakeByRef() { assert.fail("Woke a stale registration"); } };

function released(task, phase, starts) {
  assert.equal(task.phase, phase);
  assert.deepEqual(task.lifecycle, {
    frameDrops: 1, suspensionStarts: starts, suspensionDrops: starts, receiverDrops: 2,
  });
  assert.equal(task.cancel(), false);
}

assert.throws(() => createTask(kernel, "sequence"), TypeError);
assert.throws(() => createSequence({ ...kernel, sequence: x => x }, "sequence"), TypeError);
assert.throws(() => fromSequence(kernel, () => assert.fail("started early"), null), TypeError);
const fresh = createSequence(kernel, "sequence");
assert.equal(fresh.cancel(), true);
released(fresh, 3, 0);

// Each receiver owns exactly its latest registration. Unmatched signals
// have no recipient, including a signal to the second receiver too early.
const manual = createSequence(kernel, "sequence");
assert.equal(manual.signal(0, 15), false);
for (const index of [0, 1]) {
  let wakes = 0;
  assert.deepEqual(manual.poll(silent), { ready: false });
  const current = {
    wakeByRef() {
      wakes++;
      assert.equal(this, current);
      assert.equal(manual.phase, index ? 6 : 4);
      assert.throws(() => manual.poll(silent), /Reentrant/);
      assert.throws(() => manual.signal(1 - index, 5), /Reentrant/);
      assert.throws(() => manual.cancel(), /Reentrant/);
    },
  };
  assert.deepEqual(manual.poll(current), { ready: false });
  current.wakeByRef = silent.wakeByRef;
  assert.equal(manual.phase, index ? 5 : 1);
  assert.equal(manual.lifecycle.receiverDrops, index);
  for (const other of [1 - index, 2, -1, "0", undefined]) {
    assert.equal(manual.signal(other, NaN), false);
  }
  for (const bad of [-1, 2 ** 32, 1.5, NaN, undefined, 4n, "2"]) {
    assert.throws(() => manual.signal(index, bad), RangeError);
  }
  assert.equal(manual.signal(index, index ? 43 : 0xffffffff), true);
  assert.equal(manual.signal(index, 99), false);
  assert.equal(wakes, 1);
}
assert.deepEqual(manual.poll(silent), { ready: true, value: 42 });
assert.throws(() => manual.poll(silent), /terminal/);
released(manual, 2, 2);

// Cancel before delivery or while an accepted wake is queued. Neither
// the old registration nor a later signal can resume the disposed frame.
for (const index of [0, 1]) {
  for (const deliver of [false, true]) {
    const task = createSequence(kernel, "sequence");
    if (index) {
      task.poll({ wakeByRef() {} });
      assert(task.signal(0, 7));
    }
    task.poll(silent);
    const queue = [];
    task.poll({ wakeByRef() { queue.push(() => task.poll(silent)); } });
    if (deliver) assert(task.signal(index, 9));
    assert(task.cancel());
    assert.equal(task.signal(index, 11), false);
    assert.equal(queue.length, Number(deliver));
    for (const resume of queue) assert.throws(resume, /terminal/);
    released(task, 3, index + 1);
  }
}

// Corrupting the transfer between receivers must not run the continuation.
for (const override of [
  { sequence_register: (p, e) => p !== 4 && kernel.sequence_register(p, e) },
  { sequence_step: (p, e) => p === 4 && e === 0 ? 2 : kernel.sequence_step(p, e) },
]) {
  const task = createSequence({ ...kernel, ...override }, "sequence");
  task.poll({ wakeByRef() {} });
  assert(task.signal(0, 8));
  assert.throws(() => task.poll(silent), /Invalid waker registration/);
  released(task, 3, 1);
}

// Observe both microtask boundaries explicitly. Cancellation can win after
// delivery but before the wake's queued poll at either await.
for (const stop of [1, 4, 5, 6, 2]) {
  const sources = [Promise.withResolvers(), Promise.withResolvers()];
  const signals = [], calls = [];
  const observed = {
    ...kernel,
    sequence(a, b) { calls.push([a, b]); return kernel.sequence(a, b); },
  };
  const start = index => signal => {
    assert.equal(signals.length, index);
    signals.push(signal);
    return sources[index].promise;
  };
  const task = fromSequence(observed, start(0), start(1));
  assert.equal(task.phase, 1);
  assert.equal(signals.length, 1);
  for (const index of [0, 1]) {
    if (task.phase === stop) break;
    sources[index].resolve(index ? 43 : 0xffffffff);
    await Promise.resolve();
    assert.equal(task.phase, index ? 6 : 4);
    assert.equal(signals.length, index + 1);
    assert.deepEqual(calls, []);
    if (task.phase === stop) break;
    await Promise.resolve();
    assert.equal(task.phase, index ? 2 : 5);
    assert.equal(signals.length, 2);
    assert.notEqual(signals[0], signals[1]);
  }
  assert.equal(task.phase, stop);
  if (stop === 2) {
    assert.equal(await task.result, 42);
    assert.deepEqual(calls, [[0xffffffff, 43]]);
    assert(signals.every(s => !s.aborted));
    released(task, 2, 2);
  } else {
    const active = signals.at(-1);
    const starts = signals.length;
    assert.equal(task.cancel(), true);
    assert.equal(active.reason.name, "AbortError");
    assert(signals.slice(0, -1).every(s => !s.aborted));
    sources[starts - 1].reject(Error("late rejection"));
    await assert.rejects(task.result, reason => reason === active.reason);
    assert.equal(signals.length, starts);
    assert.deepEqual(calls, []);
    released(task, 3, starts);
  }
}

for (const index of [0, 1]) {
  const failure = Error("host failure");
  const broken = createSequence(kernel, "sequence");
  if (index) {
    broken.poll({ wakeByRef() {} });
    assert(broken.signal(0, 9));
  }
  broken.poll({ wakeByRef() { throw failure; } });
  assert.throws(() => broken.signal(index, 7), reason => reason === failure);
  released(broken, 3, index + 1);

  for (const [bad, expected] of [
    [() => { throw failure; }, reason => reason === failure],
    [() => Promise.reject(failure), reason => reason === failure],
    [() => -1, RangeError],
  ]) {
    let previous, active;
    const fail = signal => { active = signal; return bad(); };
    const task = index
      ? fromSequence(kernel, signal => { previous = signal; return 7; }, fail)
      : fromSequence(kernel, fail, () => assert.fail("started after failure"));
    await assert.rejects(task.result, expected);
    assert.equal(active.aborted, true);
    if (index) assert.equal(previous.aborted, false);
    released(task, 3, index + 1);
  }
}

// A nested cancellation during either transition must unwind the driver
// and drop every owned receiver, including one never polled.
for (const phase of [4, 6]) {
  let starts = 0;
  const start = () => { starts++; return 21; };
  const operation = fromSequence({
    ...kernel,
    sequence_step(p, event) {
      if (p === phase && event === 0) operation.cancel();
      return kernel.sequence_step(p, event);
    },
  }, start, start);
  await assert.rejects(operation.result, /Reentrant/);
  assert.equal(starts, phase === 4 ? 1 : 2);
  released(operation, 3, starts);
}

// Starting the second operation is user code. It can cancel immediately
// before returning a promise that ignores abort and later rejects.
const source = Promise.withResolvers();
const nested = fromSequence(kernel, () => 9, signal => {
  assert.equal(nested.phase, 5);
  assert(nested.cancel());
  assert(signal.aborted);
  return source.promise;
});
await assert.rejects(nested.result, { name: "AbortError" });
source.reject(Error("late nested rejection"));
await new Promise(setImmediate);
released(nested, 3, 2);
console.log("Sequential receiver registration, delivery, cancellation and cleanup passed.");
