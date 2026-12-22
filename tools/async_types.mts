// Checked in a fresh directory against the actual generated declarations.
import * as direct from "./noawait.mjs";
import * as ready from "./ready.mjs";
import * as pending from "./pending.mjs";
import * as never from "./suspended.mjs";
import * as wake from "./wake_once.mjs";
import * as one from "./controlled.mjs";
import * as two from "./sequence.mjs";
import { createTask, createSequence, type Waker } from "./driver.mjs";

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
// @ts-expect-error Callers cannot reset the phase or the lifecycle.
task.phase = 0;
// @ts-expect-error The observed drop count is readonly.
pair.lifecycle.receiverDrops = 9;
