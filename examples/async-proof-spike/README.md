# Async extraction and proof spike

This changes no supported compiler modes. It distinguishes clean Charon
extraction, Aeneas translation, and kernel-checked claims.

| Path | Observed result |
| --- | --- |
| Vetch pin, Charon 0.1.343 | The synchronous control extracts cleanly. Both a no-await async function and a suspending async function serialize partial LLBC with `has_errors: true`, despite process exit 0. Aeneas rejects both. |
| [Aeneas nightly 2026-12-14](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.14-b89ab1e), paired Charon 0.1.341 (`f981ec14`) | With elaborated or optimized MIR, Charon extracts ordinary async functions, including a custom future that returns Pending before Ready. Default/built/promoted MIR did not cleanly extract the async examples. |
| Matching upstream Aeneas | The synchronous control generates Lean. The no-await, ready-await and pending-await cases all fail to translate the generated `Future::poll` body at Rust's task-context conversion. The pending fixture also reports an unreachable path in its custom poll. Partial Lean is not proof. |
| Vetch pin with optimized MIR | Charon extracts the no-await, suspended, ready and pending cases cleanly. Aeneas still rejects the task-context conversion in the generated poll body. |

The pinned negative probes and Aeneas extraction control:
```sh
./check.sh /path/to/vetch-pinned-aeneas
```

The paired upstream probes (Apple Silicon asset SHA-256
`4010869075a5644a9ef77c7d7833d8f9bf2e06b79eca74fd56bd24731d98dc85`):
```sh
./check-upstream.sh /path/to/aeneas-nightly-2026.12.14
```

## A usable bounded model

`explicit.rs` has four phases and three input events. A synchronous call
advances one step; the caller owns polling, readiness, and dropping the
native future. Charon and the Vetch-pinned Aeneas generate Lean for this
synchronous function. Separately, Lean 4.36.0 kernel-checks the handwritten
`Model.lean` specification: repeated polls wait, only readiness can complete
a waiting task, and cancellation remains final for any later sequence.
All 65,536 byte state/event pairs match the synchronous Rust implementation.
`native.rs` compares it against an actual controlled Rust future on all
3,280 event sequences through length seven, including completion and drop
counts. Neither comparison is a proof of general Rust async semantics.

```sh
./check-model.sh
```

## Proofs over the generated Lean model

The pinned Charon and Aeneas regenerate `Explicit.lean` from `explicit.rs`.
`ExplicitProof.lean` imports that output and proves for every byte event that
completed and cancelled states are absorbing, and that a waiting state
completes if and only if the event is Ready. Lean checks all three without
`sorry`. This covers the generated model of the synchronous step, not the
native future, task context, or a JavaScript or Wasm backend.

Use Lean 4.36.0, the pinned Aeneas bundle and compiled Aeneas libraries
including its matching Mathlib and other dependencies. If the libraries
aren't installed under the bundle's `backends/lean/.lake`, supply their
`lib/lean` directories via `LEAN_PATH`.

```sh
./check-generated-proof.sh /path/to/vetch-pinned-aeneas
```

## Next experiment

Add the newer LLBC schema without weakening the existing checks. Then
recognize only the compiler-generated task-context conversion for a minimal
poll body whose context is demonstrably unused. Keep everything else
rejected until the model accounts for Pin, initialized frame fields,
Pending/Ready transitions, wake ordering, and cancellation/drop. Do not
admit general pointer transmutes or treat optimizer success as proof.
