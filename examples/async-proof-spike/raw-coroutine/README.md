# Correspondence for three extracted futures

This opt-in experiment checks [ready](../ready.rs), [pending](../pending.rs)
and [wake_once](../wake_once.rs) without editing the optimized coroutine LLBC.
It grants no additional compiler or certificate admission.

The [direct replay](#core-lean-replay-with-the-pinned-tools-alone) uses
only the pinned tools. For the LLBC comparison, start with the [pinned
Lean checker dependencies](../../../docs/ci.md) and use the pinned Charon 0.1.343
for both extractions. The checker builds both shared compiler
binaries for the current checkout. From the repository root, run

```sh
python3 -B examples/async-proof-spike/raw-coroutine/check.py \
  "$AENEAS_DIR" --upstream "$AENEAS_DIR"
```

Each example starts from a fresh shared compilation with canonical upstream
validation and the linked `Destruct` companion. Only pinned model LLBC reaches
the shared emitter and pinned Aeneas. The checker shares compiled Lean
libraries across all three cases and runs one worker.

## Core Lean replay with the pinned tools alone

The optional [direct check](check_pinned_mir.py) works on Linux with
the pinned nightly, its existing `rustc-dev` component and Lean.
It requires no additional Charon or Aeneas release.

```sh
python3 -B examples/async-proof-spike/raw-coroutine/check_pinned_mir.py "$AENEAS_DIR"
```

It defaults to Ready, PendingOnce and WakeOnce. Repeat `--source PATH` to
select files with one accepted task each. These three child forms support
wrapping additions with literal u32 operands. Receiver tasks have separate
[ownership checks](#receiver-ownership-using-only-the-pinned-tools).
Names and operands can vary. The driver emits the shared kernel normally.
It then reads the typed rustc constructor, resume body, destructor and
local child poll directly from the original source snapshot.

The check retains explicit MIR storage markers and adds invocation
boundaries for locals that live throughout the call. It maps pin, capture
and saved-slot paths to the logical representation in [Raw.lean](Raw.lean).
Only fixed operation names and numeric operands enter the generated
Lean bodies. Python checks the accepted plan against the pinned lowered
LLBC at the reachable poll and cancellation events, including the symbolic
continuation. These observations determine the expected effect sequences.
Lean checks each list against execution of the projected MIR operations
at every stopping point, including release before polling, cancellation
while suspended, completion and rejection of an extra poll. Copying the
context loan or the saved child must get stuck. Removing the wake call
must preserve the first suspension and remove exactly the wake event.

Pinned Charon 0.1.343 extracts all seven original coroutines at the
elaborated and optimized stages. Aeneas still rejects their task-context
conversion. This diagnostic trusts the typed probe, its projection, Python
model execution and standard future operations. It excludes unwind,
pointer provenance, physical layout and user destructors. It grants no
new compiler admission and does not translate the original coroutine in
Aeneas. Run the [native and shared JS checks](../README.md) separately.

### Receiver ownership using only the pinned tools

Run both receiver tasks together to share the probe and Lean dependencies.

```sh
python3 -B examples/async-proof-spike/raw-coroutine/check_pinned_mir.py "$AENEAS_DIR" \
  --source examples/async-proof-spike/controlled.rs \
  --source examples/async-proof-spike/sequence.rs
```

The probe links the existing [host](../async_host.rs) as an external Rust
crate. Only its receiver type may appear in the observed normal drop
instructions. One capture permits a continuation of wrapping additions.
Two captures require wrapping addition of the two delivered words in order.

[The checker](mir_receivers.py) compares the accepted task with execution
of its pinned scalar LLBC. It checks the ordered symbolic expression and
all four event codes in each supported phase for step, wake and registration.
The [parent obligations](ReceiverPaths.lean) supply each external poll
reply by receiver identity. Lean executes the projected MIR under that
contract. It checks cleanup before polling, cancellation at each wait,
preservation of all parent state on repeated Pending, release after
completion, and the symbolic result for all delivered words.

For the pair, the two suspended variants must share the actual drop flag.
The first wait holds both receivers. The second keeps the first result
and only the second receiver. Two controls omit the single saved receiver's
drop or clear the pair's untouched-owner flag. Both must still reach the
first wait, then fail to release all owners.

The [same host obligations](#owned-receivers) apply. The probe assumes a
fresh receiver waits and the caller supplies normal replies. It does not
verify the receiver implementation, callback order, scheduling or JavaScript.

## Independent rustc observation with Charon 0.1.343

On Linux with the pinned nightly and its existing `rustc-dev` component,
run this optional comparison from the repository root.

```sh
python3 -B examples/async-proof-spike/raw-coroutine/check_mir.py \
  "$AENEAS_DIR" --upstream "$AENEAS_DIR"
```

[The probe](mir.rs) reads typed MIR directly through rustc on the same
source snapshot used by the shared compiler and Charon. It asks rustc
for the constructor, generated resume and drop bodies, saved slot type
and variants, and any local child poll. Rustc exposes the destructor
here without a companion crate, so the comparison also checks the
association between the companion and the original destructor.

[The comparison](check_mir.py) follows each normal switch arm and
checks the resulting sequence against the structured operations that
[project.py](project.py) serializes for Lean. It checks 10 paths for
Ready and 12 each for PendingOnce and WakeOnce, including failed
re-polls and branches that a compliant child may never take. It allows
one consistent renumbering of temporaries per function. It accounts
for folded discriminant reads, the explicit pin read, the capture and
saved slot encodings, and unused unit locals. Eight changed LLBC inputs
must disagree. The ninth changes a Charon storage annotation, which the
Lean interpreter checks separately.

This diagnostic comparison trusts the pinned rustc APIs and both
projections. It omits unwind edges, storage annotations, no-ops and
physical byte layout. It runs without Lean, grants no new compiler or
proof admission, and leaves the pinned Charon and Aeneas unchanged.

## What the kernel checks

[project.py](project.py) serializes the upstream constructor, generated
resume method, actual local child poll when present, and companion glue
to operations on the original locals, projections and branch tables.
[Raw.lean](Raw.lean) executes these operations. Moves empty their source,
a saved child cannot be overwritten, and only the return slot may remain
live on exit. The saved field is accessible through the exact nested
projection under variant 3 while the frame still has tag 0. The interpreter
records saves, flag writes, wakes, tag changes, replies, discriminant reads
and successful destruction in order.

| Stop | Ready | PendingOnce | WakeOnce |
| --- | --- | --- | --- |
| Before polling | release tag 0 | release tag 0 | release tag 0 |
| After one poll | Ready, release tag 1 | Pending, cancel tag 3 | one wake before Pending, cancel tag 3 |
| After two polls | blocked | Ready, release tag 1 | Ready with no second wake, release tag 1 |

[Correspondence.lean](Correspondence.lean) compares these three stopping
points with a schedule from [AsyncProtocol](../AsyncProtocol.lean).
Separately, it compares the pinned Aeneas and shared JavaScript step and
wake exports for arbitrary protocol event traces. The same symbolic answer
from the original poll must agree with both value exports for every u32,
including overflow. The JS proof uses JsCore with the actual module bytes
and public export. The value, step and wake bindings must have arities
one, two and two. The program must be a single well-formed module with
no imports, initializers or `then` export that could intercept dynamic
imports. An extra registration export would change the driver's mode.
Three controls add a module constant or change the `sync_add` export to
`awaiting_register` or `then`. Each must fail the binding check.
Axiom reports and controls are required on every run.

[controls.py](controls.py) changes copies of the validated WakeOnce extraction
after validation. Lean must distinguish all nine edits from the original
trace. They cover a wrong saved field, shared pin loan, copying the child,
missing flag update, wrong waker, wrong publication tag, missing suspended
destructor return, live context at return and wrong wrapping operand.
Separate checks reject repeated release, post-release polling and an extra
poll after completion.

## Trust and limits

The theorem starts at the serialized operation lists. It trusts rustc and
Charon, Python declaration lookup and serialization, the association of the
companion destructor with the original frame, and pinned Aeneas extraction.
Types, generics, borrow proofs and unwind edges are outside the projection.
An unsupported live operation blocks execution. The panic loops have no
successful interpretation here.

This is a logical slot model under Rust's alias and Pin guarantees. It assumes
standard IntoFuture, Pin, Ready, task-context token and borrowed-waker
behavior. It checks neither layout nor pointer provenance. Each poll has a
scoped context that cannot be stored in these frames. These examples have
no user Drop effects. The caller releases the frame after glue returns.

WakeOnce requests a wake before publishing tag 3. The JS driver first advances
its phase and then invokes the callback. Correspondence covers the wake
request under normal callbacks that neither reenter nor inspect intermediate
state. Callback timing, panic, scheduling, user destructors and browser
integration remain outside this result.

## Owned receivers

For [controlled](../controlled.rs) and [sequence](../sequence.rs), run the
separate parent ownership check from the repository root.

```sh
python3 -B examples/async-proof-spike/raw-coroutine/check.py \
  "$AENEAS_DIR" --upstream "$AENEAS_DIR" --receiver-paths
```

This path uses core Lean and the normal shared compilation checks. It runs a
native probe of the [host](../async_host.rs) first. The generated parent
poll and frame destructor call opaque receiver methods in the task LLBC.
[ReceiverPaths.lean](ReceiverPaths.lean) supplies their possible normal
poll replies as explicit obligations keyed by receiver identity. A missing,
extra or misdirected reply fails the check. Each precise destructor call
consumes a live owner. Moving a pinned child or releasing a frame that
still owns a receiver also fails.

| Point | Tag | Controlled cleanup | Sequence cleanup |
| --- | --- | --- | --- |
| Before first poll | 0 | Original receiver | Both captures in order |
| First wait | 3 | Saved receiver | First, then the untouched second according to the drop flag |
| Second wait | 4 | Unreachable | Second only |
| After completion | 1 | No further receiver | No further receiver |

A repeated Pending reply leaves the entire parent state unchanged.
Delivering the first value in a pair drops that receiver before the next
poll in the same call. The second wait retains the first value. Completing
the task drops the last receiver and returns the expected ordered wrapping
expression for arbitrary symbolic responses. Seven mutations check captures,
drop order, the unpolled flag, missing drops, tag publication and operand order.

The external obligations are that a fresh receiver waits, registration
replaces the previous waker, a valid signal detaches the latest registration
and publishes one value before waking, and a later poll consumes that value.
An early or duplicate signal has no effect. Receiver destruction must clear
both the registration and the payload. These operations must return normally.
[The native probe](receiver_callbacks.rs) observes lifecycle state inside
wake and waker destruction. The parent proof does not verify the host code,
aliasing, panic paths, or JavaScript. For independent native comparisons
and shared export and protocol proofs, run

```sh
python3 -B tools/verify_async.py "$AENEAS_DIR" --check-upstream "$AENEAS_DIR" \
  --proof-case controlled --proof-case sequence
```

For a single run that also connects the original terminal poll to the
emitted receiver exports, use

```sh
python3 -B examples/async-proof-spike/raw-coroutine/check.py \
  "$AENEAS_DIR" --upstream "$AENEAS_DIR" --receiver-exports
```

This includes the native probe and parent checks. Lean also validates the
pinned Aeneas protocol and the exact emitted JavaScript module's public
bindings, registration, step and wake exports. For every delivered u32
or ordered pair, the terminal reply's symbolic expression must explain
the pinned value function and the public value export in JsCore.

The external poll and destructor obligations still apply. In particular,
arbitrary shared protocol histories are checked independently of the
parent's conditional poll transitions. The proof does not relate native
callback timing to the JS driver or verify the host implementation.
