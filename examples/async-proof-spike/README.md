# Safe Rust async tasks in Vetch

The [experimental async frontend](../../tools/compile_async.py) compiles a closed
subset of safe Rust to **shared Core IR → Oxc JavaScript**. You can run a ready
future, drive a task through a real pending poll, replace a waker, cancel an
in-flight operation, and resume from a promise, timer or fetch. Start with
[ready.rs](ready.rs), then [wake_once.rs](wake_once.rs) and
[controlled.rs](controlled.rs). [sequence.rs](sequence.rs) retains the first
reply while a second receiver is pending.

The ordinary crate compiler still rejects native coroutine LLBC. The frontend
checks the entire Rust file, builds a synchronous state machine in Rust and
passes that through pinned Charon and the same shared compiler as ordinary
crates. The [host driver](driver.mjs) owns the suspended frame. All transition,
wake, registration and value functions come from the shared emitter.

## Run it

Run from the repository root after the [pinned setup](../../CI.md). Set
`AENEAS_DIR` to the unpacked bundle. The output directory must be fresh.
No Lean build or alternative toolchain is needed for the runtime checks.

### Try the browser example

Build and check the tasks, then serve only the [demo](demo/index.html)
directory on loopback. Choose a fresh directory each time.

```sh
python3 tools/verify_async.py "$AENEAS_DIR" --demo target/async-site &&
  python3 -m http.server 8000 --bind 127.0.0.1 --directory target/async-site
```

Open `http://127.0.0.1:8000/`. The page runs a local promise, fetches the
included [message](demo/message.txt), starts a short timer and awaits two
replies. Try **Start 30 s timer** and **Cancel timer**. Cancelling before
the timer fires releases one wait and one frame without a wake. The
[page script](demo/demo.mjs) counts true results of the generated wake
functions and reads drop counts from the live handles. The host and
scheduler are tested separately from the Lean proofs.

The site contains the two emitted kernels, two host modules, HTML, page
script and text input. Add `--chrome /path/to/chrome` to check the staged
page and buttons in Chromium. Use a separate `--output` directory if you
also need the compiler artifacts. Stop the server with Ctrl+C.

### Use the modules directly

```sh
python3 tools/verify_async.py "$AENEAS_DIR" --output target/async-demo
```

This compiles all seven examples, builds a native Rust oracle, replays the same
event sequences on the emitted modules and checks the promise and timer
adapters. Try the generated modules in Node 24 or in a browser ES module
served from the repository root.

```js
import * as ready from "./target/async-demo/ready.mjs";
import * as wake from "./target/async-demo/wake_once.mjs";
import * as receiver from "./target/async-demo/controlled.mjs";
import * as pair from "./target/async-demo/sequence.mjs";
import { createTask } from "./examples/async-proof-spike/driver.mjs";
import { fromPromise, fromSequence, afterTimer, fetchLength } from "./examples/async-proof-spike/browser.mjs";

let wakes = 0;
const context = { wakeByRef() { wakes += 1; } };
const immediate = createTask(ready, "awaiting", 41);
console.log(immediate.poll(context)); // { ready: true, value: 42 }

const task = createTask(wake, "with_wake", 41);
console.log(task.poll(context), wakes); // { ready: false }, 1
console.log(task.poll(context));        // { ready: true, value: 42 }

const operation = fromPromise(receiver, () => Promise.resolve(41));
console.log(await operation.result);    // 42
console.log(operation.lifecycle);       // one frame and one suspension released

const two = fromSequence(pair, () => Promise.resolve(11), () => Promise.resolve(31));
console.log(await two.result);          // 42, after two wakes
console.log(two.lifecycle);             // two receivers, two suspensions, one frame released

const timer = afterTimer(receiver, 60000, 41);
console.log(timer.cancel());            // true, clears the timer
await timer.result.catch(error => console.log(error.name)); // AbortError
console.log(timer.cancel());            // false

// In a browser, serve a local same-origin resource.
if (typeof document !== "undefined") {
  const request = fetchLength(receiver, "./examples/async-proof-spike/ready.rs");
  console.log(await request.result);    // UTF-8 byte count plus one
}
```

The single-receiver Rust continuation adds one with wrapping arithmetic. A host
operation delivers an unsigned 32-bit value, so `0xffffffff` becomes zero.
`fromPromise` passes an `AbortSignal` to its start function. A thrown error,
a rejected promise or an invalid payload cancels the frame, aborts the active
signal and propagates the error. This lets a sibling request in `Promise.all`
stop even after the group rejects. Explicit cancellation also aborts the
active signal and suppresses queued and late callbacks.

`fetchLength` accepts a URL or a `Request`. It combines the request’s own signal
with the task signal using `AbortSignal.any`. Either signal can stop a network
request. When an already aborted request transfers an upload stream, the
adapter cancels the stream once and rejects with the caller’s reason. It does
not wait for stream cleanup to finish.

For `data:` and `blob:` URLs the adapter counts bytes as they arrive and
cancels the local body stream. This avoids an uncaught error in Node 24 when
cancellation races with delivery of a local response. A user-supplied operation
that ignores its signal may keep running in the host.

`fromSequence` starts each operation only after its receiver registers.
The second start follows delivery and consumption of the first result. Each
receives its own `AbortSignal`. Cancelling during the first operation never
starts the second one. For a renamed Rust function, pass its name as the
last argument to any adapter, for example `fromPromise(kernel, start, "load")`.

For a single file, choose an unused output basename. Use `--certify` to
require Lean for **every** export and the task protocol before publication.

```sh
python3 tools/compile_async.py --certify "$AENEAS_DIR" \
  examples/async-proof-spike/controlled.rs target/controlled.mjs
```

Alongside the module, inspect `.d.mts`, `.async.json` (source digest, tasks,
operations), `.lowered.rs`, `.llbc` and, for a certified build,
`.certified/report.json` and the generated proofs in `.certified/work`.
The protocol theorem is regenerated and checked in a temporary directory.
Publishing requires hard links. The module appears last. Publication across
multiple files cannot be crash-atomic.

## Supported Rust and host contract

| Source | Native behavior | Host action |
| --- | --- | --- |
| [noawait.rs](noawait.rs) | Lazy `async fn` with pure `u32` arithmetic | One poll completes |
| [ready.rs](ready.rs) | `std::future::ready(x).await` and an ordinary control | One poll completes, no wake |
| [pending.rs](pending.rs) | Owned child returns `Pending` once without waking | The caller must poll again |
| [suspended.rs](suspended.rs) | `core::future::pending::<()>()` | Every poll waits until cancellation |
| [wake_once.rs](wake_once.rs) | Child wakes by reference and returns `Pending` | Re-poll after the callback returns |
| [controlled.rs](controlled.rs) | Await an owned [one-shot receiver](async_host.rs) | Poll to register, deliver one `signal(value)`, poll to resume |
| [sequence.rs](sequence.rs) | Await two owned receivers in order and combine their results with `wrapping_add` or `wrapping_sub` | First poll registers receiver 0. Signal 0, poll, signal 1, poll to complete. |

A Rust file may contain multiple public functions within the supported
grammar. Names and literal operands may vary. Single-word continuations allow
`wrapping_add`, `wrapping_sub` and `wrapping_mul` with `u32` literals. The
[parser](../../emitter/src/bin/async-lower/main.rs) and
[child checks](../../emitter/src/bin/async-lower/suspension.rs) validate whole
syntax trees, including import paths, field order, initialization, pin type,
writes, wake order and the move into the await. Rustc type-checks the same
source snapshot with unsafe code forbidden. Unknown effects, custom user
destructors, escaping references, arbitrary poll bodies, executors and
self-referential frames remain outside this grammar. A valid Rust rewrite
can therefore be refused. A successful runtime test alone cannot establish
eligibility for a certificate.

A single receiver or standard ready future can bind its result before the
continuation, as in `let reply = ch.await; reply.wrapping_add(1)`. The
binding must be an immutable identifier. It may shadow the input. The rest
of the function must use that word directly or apply the wrapping operations
above. The optional upstream comparison reconstructs the named local and
checks its definition and uses in optimized LLBC.

Every receiver starts fresh. The driver creates distinct channels with no
prior poll, registration, buffered value or completion. A Rust caller could
poll a receiver, send to it, then move it into an async function. That
preloaded receiver could finish at its first await. The JS interface takes
no external receiver objects and does not model that calling convention.

Use `createTask` for lifecycle operations. Calling the raw scalar exports
directly does not create a Rust-like task. The numeric phases are fresh (0),
waiting (1), complete (2), cancelled (3) and signalled (4). The driver
accepts a synchronous, non-reentrant `wakeByRef()` callback. Schedule any
later poll after it returns. The driver ignores the return value and cannot
observe an asynchronous rejection. A pending receiver keeps only
the latest registration. A signal consumes it before waking, stores the
payload and waits for another poll. A second signal cannot overwrite it.
Cancellation before polling, while waiting or after signalling releases the
frame exactly once and skips the continuation. A poll after termination
throws. The host must explicitly cancel a pending task it abandons.
Garbage collection provides no deterministic Rust destructor semantics.

For `createSequence(kernel, "sequence")`, use `signal(0, x)` for the first
receiver and `signal(1, y)` for the second. In phases 5 and 6 the second
receiver is waiting and signalled respectively. The frame owns both receivers
from creation. Cancellation drops both, including a receiver never polled.
Only a started suspension contributes to `suspensionDrops`. Early, duplicate
and late replies have no effect.

## Verification and fast feedback

```sh
# Short cycle, including native comparisons
python3 tools/validate.py async --aeneas-dir "$AENEAS_DIR"

# Real browser operations, including a local HTTP stream cancelled in flight
python3 tools/verify_async.py "$AENEAS_DIR" --both-profiles --chrome /path/to/chrome

# Narrow Lean rerun, then the full kernel batch with negative controls
python3 tools/verify_async.py "$AENEAS_DIR" --proof-case controlled --mutations
python3 tools/verify_async.py "$AENEAS_DIR" --proofs --mutations --jobs 2 \
  --both-profiles --chrome /path/to/chrome --timings-json target/async-timings.json
```

The proof command uses one worker by default. Pass `--jobs 2` to check
independent examples together on a machine with enough memory. It starts
the two longest histories first and reports all failures in selection order.
Without `--jobs`, the command honors `VETCH_AENEAS_FIXTURE_WORKERS`.

`--both-profiles` replays identical LLBC on both shared profiles. Their
`.d.mts` declarations must match byte for byte. A strict
[TypeScript consumer](../../tools/async_types.mts) checks the driver and
browser APIs, including calls that must fail type checking.

The first six cases cover all 3,280 poll/signal/cancel sequences of length zero
through seven at four input values, yielding 78,720 native histories per
profile. [The two-receiver oracle](sequence_trace.rs) adds a fourth event,
exercises all 21,845 histories through length seven with four input pairs
and [compares](sequence_compare.mjs) both argument order and drop counts.
Together these yield **166,100 histories per profile**. The variants suite
adds 28,784 native observations, including renames, arithmetic around `await`,
ready results bound alongside self-waking and passive children, and a mixed
receiver crate whose ordered subtraction detects swapped operands.
Live Chromium checks timer disposal, HTTP errors, late fulfillment,
cancellation after signal and an actual connection closed before the response
finishes. It also runs a fetch followed by a timer and cancels each stage
independently.

For all seven examples, the strict proof batch checks 23 exports and
41 semantic edits. It replays frontend lowering, regenerates the Aeneas model
and binds the **exact** emitted compact-control bytes. Lean checks the
scalar translation for all typed inputs and the modeled boundary refusals.
[AsyncProtocol.lean](AsyncProtocol.lean) relates the step, wake and registration
exports to the generated model for all phase/event combinations. Induction
extends the result to arbitrary finite event sequences under the modeled
driver, including replacement of registrations and single release of
suspensions. For `controlled`, the receiver proof tracks the exact accepted
`u32` through any further signals and polls. Completion passes that value to
the certified continuation. Cancellation clears it and prevents later wakes.
[AsyncSequence.lean](AsyncSequence.lean) also tracks both
accepted values across intervening events and proves that an ignored
signal leaves the frame unchanged. The completion proof preserves the
ordered pair consumed by the separately certified value function.

This proof starts at the synchronous model. The source
transformation, native Rust executor, JavaScript host, scheduling, exceptions,
DOM and network remain outside the theorem. The native and browser checks
exercise those boundaries separately.

## Why lower before Charon?

The pinned release is unchanged. In the extraction experiment, Charon exited
successfully even for partial data. Always inspect `has_errors`.

| Extractor | Ordinary control | Seven async inputs, default/built/promoted | Seven async inputs, elaborated/optimized |
| --- | ---: | ---: | ---: |
| Pinned Charon 0.1.336 | 10/10 clean | 0/42 | 0/28 |
| Isolated Charon 0.1.341 | 10/10 clean | 0/42 | 28/28 |
| Isolated Charon 0.1.343 | 10/10 clean | 0/42 | 28/28 |

Counts include structured and unstructured extraction. Both newer LLBC schemas
use linked definition paths. Both paired Aeneas versions reject the
generated task-context conversion in `Future::poll`, even without an await.
The compiler refuses partial extraction. It never erases a transmute or
feeds a newer LLBC schema to the pinned decoder.

To run the independent checks, unpack one of the following Linux x86-64
archives into a separate `UPSTREAM` directory. Both use the existing
`nightly-2026-11-25` Rust toolchain. Leave the pinned bundle in `AENEAS_DIR`.

| Release | Charon | Archive SHA-256 |
| --- | --- | --- |
| [December 14](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.14-b89ab1e) | 0.1.341 | `c7f37e5b603cc3c8051f91eb0f2a2a52fc3980d58c838622ea7bc2ef25108061` |
| [December 21](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.21-6aaefc2) | 0.1.343 | `95f26748677273e24d451bc9e2e02367343121b0a6011b6f842f9f166b40ee97` |

```sh
python3 tools/verify_async.py "$AENEAS_DIR" --check-upstream "$UPSTREAM"
python3 examples/async-proof-spike/check-extraction.py \
  --aeneas-dir "$AENEAS_DIR" --upstream "$UPSTREAM" --json
```

To isolate a different Aeneas blocker, run this two-input check without
a coroutine, `Future`, `Pin` or an executor. Omit `--upstream` for a pinned-only
run. Each Charon must extract both original functions with `has_errors = false`.

```sh
python3 examples/async-proof-spike/check-extraction.py --context-only \
  --aeneas-dir "$AENEAS_DIR" --upstream "$CHARON_343_DIR"
```

Each matching Aeneas translates the empty function taking `&Context<'_>`
and rejects the same body taking `&mut Context<'_>` in
`SymbolicToPureValues.ml`. Any other outcome fails the check. The shared
reference is a diagnostic control only. Rust's `Future::poll` requires a
mutable context. Neither outcome tests coroutine conversion or verifies
the generated Lean.

The optional [checker](../../tools/validate_async_llbc.py) compares optimized
coroutines against a second extraction derived from the plan, including
frame layout, poll calls, cleanup and drop edges. The seven examples have
62 corruption tests with 0.1.341. With 0.1.343 the reader preserves every
declaration index, including unused slots. It also rejects 14 edits to the
slot wrappers. The canonical comparison checks the complete wire document
after masking source locations, comments and text. To run all 240 extraction
checks in one pass, repeat `--upstream` with the second bundle.

A separate [poll comparison](../../tools/check_async_bridge.py) executes
the extracted upstream constructors, reachable polls and local child polls
against the pinned synchronous LLBC. It follows actual branches, verifies
that repeated pending polls preserve the frame, and compares wake and
registration requests, receiver consumption and normal drops. Symbolic
payloads retain operand order even for wrapping addition. On the seven
examples this covers 16 poll transitions and rejects 33 changed comparisons,
including 14 of the upstream edits and 19 changes to the lowered model.

### Checking cancellation against the original frame

The [destructor check](../../tools/check_async_drops.py) adds one temporary
upstream extraction per source file. A helper creates each future and lets it
go out of scope, making the generated `Destruct` method reachable. The checker
requires the original constructor signature and frame layout. It follows
the destructor's normal branches on copies of the **original** constructor
and poll states, then compares cancellation with the pinned scalar model.
The augmented crate is discarded before the command returns.

The seven examples cover 16 live cancellations and six completed frames.
`sequence` drops both receivers in order when cancelled before the handoff,
only the second one afterwards, and neither on disposal after completion.
The [controls](../../tools/check_async_evidence.py) reject 20 edits that
leave normal polls unchanged. These include a disabled ownership flag for
the unpolled second receiver, missing or repeated drops and 13 changes to
cancellation results. The ownership flag edit also belongs to the canonical
replay, so the counts overlap.

These executable checks assume standard library futures, fresh host receivers
and nonthrowing callbacks. They track task contexts by identity and observe
which receiver destructors run. They cannot justify a pointer conversion or
verify the foreign destructor body, executor, unwinding or panic cleanup.
Native Rust traces separately exercise the host's actual disposal effects.
Only the pinned synchronous LLBC is used for code generation. The Lean proof
still starts at that synchronous model.

### Original optimized coroutine paths

For [ready](ready.rs), [pending](pending.rs) and [wake_once](wake_once.rs),
the [raw coroutine check](raw-coroutine/README.md) reads an independent
0.1.343 extraction without rewriting its instructions. Lean executes the
projected constructor, child and parent polls, and destructor. It compares
the resulting event sequences and every `u32` result with the pinned Aeneas
model and the precise shared JS file. The check includes stopping before the
first poll, cancellation during suspension and release after completion.

The proof assumes correct serialization of the LLBC operations, standard
Pin and context semantics, and callbacks that cannot inspect a partial
transition. It distinguishes a wake request from invocation of a host
callback. The projection has no role in production emission. Raw coroutine
translation in Aeneas remains blocked.

For [one or two owned receivers](raw-coroutine/README.md#owned-receivers),
`--receiver-paths` checks the original parent coroutine and observes wake
and cancellation order in native Rust. `--receiver-exports` adds the exact
shared module and the pinned Aeneas result for every possible delivered
word or pair of words. Both rely on an explicit contract for the opaque
receiver. The unary task proofs also connect the original input to the
first or second poll result, cancellation and wake and drop counts across
every finite event history under normal callbacks.

### Conditional first polls

By default this [experiment](first-poll/check.py) accepts only the exact
Linux x86-64 extractions of [noawait](noawait.rs) and [ready](ready.rs).
Keep the pinned Lean libraries in `AENEAS_DIR` and choose either
upstream bundle from the table above.
Each pair has separate executable, input and derived LLBC digests.
Choose a fresh output directory for each run.

```sh
python3 examples/async-proof-spike/first-poll/check.py \
  "$AENEAS_DIR" "$UPSTREAM" target/first-poll --shared
```

Each native wrapper pins a fresh future, polls once with a no-op waker and
drops it. The check runs 196,608 native calls per example. Inlining removes
the context conversion. Aeneas must still reject the unmodified frame.
Inspect `changes.diff` to see exactly what was rewritten for translation.

The [path selector](first-poll/poll_path.py) reads Charon's pretty-print of
both optimized drivers. It selects the fresh `Unresumed` path and, in
`ready`, the initialized `Some` child. It omits storage markers, other arms
and unwinding. In `positive/Projected.lean`, Lean requires the
[model](first-poll/Frame.lean) to reproduce every selected instruction and
branch decision, including operands, before checking the two paths return
the same word and drop the frame once. Retagging preserves the captured
word when the tag is disjoint. Replacing the saved pinned child with a
local borrow agrees after reading and clearing the slot. The model rejects
an early or repeated drop, an overlapping tag, a skipped clear and a
borrow before saving. Rebuilding a frame with a changed capture would
invalidate the argument.

The [observer proof](first-poll/Observed.lean) connects both paths to the
Aeneas translation of the rewritten driver for every `u32`. Changing addition
to subtraction must [change its result](first-poll/Subtracted.lean) and
invalidate the original proof. The checks allow only standard Lean foundations
in these claims. Unused trait declarations still mention external axioms.

`--shared` also compiles the original Rust through the pinned shared emitter.
A [kernel proof](first-poll/Shared.lean) parses each fresh `positive/kernel.mjs`
and checks the three public calls in JsCore. Polling phase zero with event
zero returns phase two (ready), requests no wake and yields the same
`x.wrapping_add(1)` for every input. Omit the flag to skip the shared build
and these calls. Neither experimental LLBC file goes to code generation.

This is conditional evidence about two successful first polls. It trusts
the extraction, Charon's rendering, the path selector, the model's field
layout interpretation, transparent Pin projection preserving the sole
pointer, no observable reads through aliases, and nonthrowing standard
drop. It does not verify general Rust pointer semantics, suspension,
cancellation, panic cleanup, compiler correctness or a JavaScript engine.

### One suspension and resumption

Run the [pending example](pending.rs) separately using the December 21
Linux x86-64 bundle. This experiment exercises a real suspension and a
manual second poll. The future does not request a wake.

```sh
python3 -B examples/async-proof-spike/first-poll/check.py \
  "$AENEAS_DIR" "$UPSTREAM" target/two-polls --pending --shared
```

The [native driver](first-poll/pending/subject.rs) runs all four combinations
of `start` and `resume` on 196,608 input words. Each row disposes of the
frame exactly once. A poll is event 0 and cancellation is event 2.

| Stop | Returned trace | Rust tag at drop | Shared phases |
| --- | --- | --- | --- |
| Before polling | `Before` | 0 | 0 → 3 |
| After suspension | `Once(Pending)` | 3 | 0 → 1 → 3 |
| After resumption | `Twice(Pending, Ready(x.wrapping_add(1)))` | 1 | 0 → 1 → 2 |

Both polls are inlined into the optimized driver. Charon leaves the
standalone poll methods opaque. Raw Aeneas must still reject the child
store into the inactive variant. The [selector](first-poll/pending/slots.py)
finds both polls by following the switches in `subject::drive`. Before editing
either poll, it matches the stored place to the mutable borrow, checks local
uses and follows all three drops into their generated bodies. It checks the
16-byte frame layout, with the capture at byte 0, the child value at 4, its
flag at 8 and the tag at 12.

The derivative models the initialized field as `PendingOnce`, constructs
`Suspend0` before borrowing its child, moves the loan into Pin, writes the
flag through its pointer and rebuilds `Returned` with the captured word.
It keeps both flag tests, both frame matches and both writes of tag 3.
The [controls](first-poll/pending/controls.py) renumber statement IDs in
memory and require the same edits. They also change a projection, a loan,
a use, a pointer, a tag and cleanup independently. The selector must reject
each change before editing either poll. Both full-file hashes remain required.

The [control replay](first-poll/pending/Control.lean) follows the original
and rewritten Charon listings in Lean. Both arms of each normal branch
reach the kernel. The caller's inputs, the saved child flag and the current
tag select the path. While the tags differ, replay permits only the child
operations and rejects an early frame match, tag load, resume decision,
drop or return. The tag reads at frame matches and final cleanup agree
on both listings. They are `[0]`, `[0, 3]` and `[0, 3, 1]` respectively for
the three stops above.

In the same Lean invocation, six edits exercise each control tree. Replay
must reject a premature tag load, cleanup, return or unknown observer.
It must also reject deletion of the flag update or tag publication. These
twelve checks concern the replay model. The separate altered Aeneas model
below checks the actual result of leaving the flag unset.

The [Lean model](first-poll/pending/Suspend.lean) requires every executed
instruction to match those paths, including the generated destructor.
Its three arms return unit. This child owns a bool and a word.
A control suppresses the flag update and [proves](first-poll/pending/Unmarked.lean)
that the second poll stays pending. For every input and stop choice the
[shared proof](first-poll/pending/Calls.lean) checks the corresponding
public calls on the freshly parsed module, including no wake, cancellation,
closed states and the completed value.

The experiment trusts extraction, the conversion of printed instructions
to control structure, and the interpretation of Pin projections as accesses
to the initialized child. The check rules out explicit early observations
in this driver's normal control flow. It cannot exclude hidden aliases.
Lifetime markers and unwind edges are omitted, and reaching either panic
loop fails the replay. A second Charon extraction exposes the transparent
`MaybeUninit` union and `ManuallyDrop` struct. It checks their fields and
generic layout expressions. Hiding just
those declarations must reproduce the original LLBC byte for byte. Aeneas
cannot translate the union, so this evidence stays separate from the proof.
The model covers successful paths, without proving Rust memory operations,
unwinding, general suspension, custom destructors, scheduling or wake callbacks.

## Earlier experiments

The original extraction failures, explicit synchronous step and model
proofs remain reproducible independently. These scripts require `jq`.
The model covers all 65,536 byte-state/event pairs. Its generated Lean proof
checks terminal states and readiness of the explicit step.

```sh
bash examples/async-proof-spike/check.sh "$AENEAS_DIR"
bash examples/async-proof-spike/check-model.sh
bash examples/async-proof-spike/check-generated-proof.sh "$AENEAS_DIR"
bash examples/async-proof-spike/check-upstream.sh "$UPSTREAM"
```
