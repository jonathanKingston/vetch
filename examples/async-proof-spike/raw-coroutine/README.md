# Correspondence for three extracted futures

This opt-in experiment checks [ready](../ready.rs), [pending](../pending.rs)
and [wake_once](../wake_once.rs) without editing the optimized coroutine LLBC.
It grants no additional compiler or certificate admission.

Start with the [pinned Lean checker dependencies](../../../CI.md) and a
separate Charon 0.1.343 directory. The checker builds both shared compiler
binaries for the current checkout. From the repository root, run

```sh
python3 -B examples/async-proof-spike/raw-coroutine/check.py \
  "$AENEAS_DIR" --upstream "$CHARON_343_DIR"
```

Each example starts from a fresh shared compilation with canonical upstream
validation and the linked `Destruct` companion. Only pinned model LLBC reaches
the shared emitter and pinned Aeneas. The checker shares compiled Lean
libraries across all three cases and runs one worker.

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
