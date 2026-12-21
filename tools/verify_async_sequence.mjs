// Host scheduling and ownership checks for the emitted sequence.rs kernel.
import assert from "node:assert/strict";
import { pathToFileURL } from "node:url";
import { createSequence, createTask } from "../examples/async-proof-spike/driver.mjs";

if (process.argv.length !== 3) throw Error("usage: node verify_async_sequence.mjs MODULE.mjs");
const kernel = await import(pathToFileURL(process.argv[2]));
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
}
console.log("Sequential receiver registration, delivery, cancellation and cleanup passed.");
