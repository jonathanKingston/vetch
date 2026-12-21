// Checked in a fresh directory against the actual generated declarations.
import * as direct from "./noawait.mjs";
import * as ready from "./ready.mjs";
import * as pending from "./pending.mjs";
import * as never from "./suspended.mjs";
import * as wake from "./wake_once.mjs";
import * as one from "./controlled.mjs";
import * as two from "./sequence.mjs";
import { createTask, createSequence, type Waker } from "./driver.mjs";
import { fromPromise, fromSequence, afterTimer, fetchLength } from "./browser.mjs";

const waker: Waker = { wakeByRef() {} };
const task = createTask(ready, "awaiting", 41);
const schedule = () => { queueMicrotask(() => {}); };
task.poll({ wakeByRef: schedule });
// @ts-expect-error The driver does not await a waker.
task.poll({ async wakeByRef() {} });
// @ts-expect-error Explicitly typed wakers are synchronous too.
const delayed: Waker = { async wakeByRef() {} };
const poll = task.poll(waker);
if (poll.ready) {
  const result: number = poll.value;
} else {
  // @ts-expect-error Pending carries no result.
  poll.value;
}
createTask(direct, "add", 2).cancel();
createTask(pending, "with_pending", 5).poll(waker);
createTask(wake, "with_wake", 5).poll(waker);
createTask(never, "suspended").cancel();
createTask(one, "controlled").signal(3);
const pair = createSequence(two, "sequence");
pair.signal(1, 2);
const drops: number = pair.lifecycle.receiverDrops;
const done: Promise<number> = fromPromise(one, signal => signal.aborted ? 0 : Promise.resolve(42)).result;
fromSequence(two, () => 11, () => 31).cancel();
afterTimer(one, 10, 41).cancel();
fetchLength(one, new URL("https://example.invalid")).cancel();

const named = {
  load: one.controlled, load_step: one.controlled_step,
  load_wake: one.controlled_wake, load_register: one.controlled_register,
};
fromPromise(named, () => 32, "load");
// Omitting a name, including passing undefined, selects "controlled".
function optionalName(label?: "load") {
  const both = { ...one, ...named };
  fromPromise(both, () => 32, label);
  afterTimer(both, 10, 41, label);
  fetchLength(both, "data:,hello", label);
  // @ts-expect-error An optional name also requires the default export.
  fromPromise(named, () => 32, label);
  // @ts-expect-error A timer needs a receiver even if label is undefined.
  afterTimer(named, 10, 41, label);
  // @ts-expect-error A fetch needs a receiver even if label is undefined.
  fetchLength(named, "data:,hello", label);
}
// @ts-expect-error A type argument alone cannot select a receiver at runtime.
fromPromise<"load">(named, () => 32);
// @ts-expect-error The renamed timer still requires an explicit name.
afterTimer<"load">(named, 10, 41);
// @ts-expect-error The renamed fetch still requires an explicit name.
fetchLength<"load">(named, "data:,hello");
const batch = {
  pair: two.sequence, pair_step: two.sequence_step,
  pair_wake: two.sequence_wake, pair_register: two.sequence_register,
};
fromSequence(batch, () => 11, () => 31, "pair");

// @ts-expect-error Ready requires an input.
createTask(ready, "awaiting");
// @ts-expect-error An ordinary function lacks the task protocol.
createTask(ready, "sync_add", 0);
// @ts-expect-error A receiver receives its input by signal.
createTask(one, "controlled", 1);
// @ts-expect-error A binary continuation owns two receivers.
createTask(two, "sequence");
// @ts-expect-error A unary continuation cannot consume a pair.
createSequence(one, "controlled");
// @ts-expect-error Receiver indices are zero based.
pair.signal(2, 7);
// @ts-expect-error A number cannot replace the waker.
pair.poll(1);
// @ts-expect-error The host can only deliver a number.
fromPromise(one, async () => "bad");
// @ts-expect-error A renamed receiver must specify its name.
fromPromise(named, () => 1);
// @ts-expect-error A single registered receiver cannot serve as a pair.
fromSequence(one, () => 1, () => 2, "controlled");
// @ts-expect-error A direct continuation has no registration.
afterTimer(ready, 1, 1, "awaiting");
// @ts-expect-error Callers cannot reset the phase or the lifecycle.
task.phase = 0;
// @ts-expect-error The observed drop count is readonly.
pair.lifecycle.receiverDrops = 9;
