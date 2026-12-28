# Compiler roadmap

**The shared compiler is now the default.** The production path is Charon
LLBC → shared Core IR → JavaScript ES modules printed by Oxc. Keep new syntax,
crate comparisons and translation validation on that path. Use the old
printer only to compare against historical behavior. See the
[ranked implementation plan](../SYNTAX-ROADMAP.md) and [current support](rust-support.md).

Run two workstreams in parallel.

1. **Safe async Rust.** Start with [ready futures](../examples/async-proof-spike/ready.rs),
   then exercise real suspension, waker replacement, cancellation, and
   [two sequential receivers](../examples/async-proof-spike/sequence.rs). Compare
   original Rust against emitted code, check the lowered model and exact
   compact JavaScript in Lean, and exercise promises, fetch and timers in
   Chromium. Keep [direct coroutine extraction](../examples/async-proof-spike/README.md)
   isolated until Charon and Aeneas can handle the same representation.
2. **Rust coverage.** Fix observable mismatches first. Next broaden iterator
   adapters, borrowed text, target-width arithmetic and public paths using
   the [locked dependency survey](../tools/probe_crates.py). Add concrete
   compositions and proof registrations alongside each feature.

For each change, record accepted Rust, proven properties, native comparisons
and deliberate refusals in the [PR template](../.github/PULL_REQUEST_TEMPLATE.md).

## Delivery order and landed baseline

The current baseline includes verified scalar expression emission and Aeneas
counter bounds proofs. The full gate compares shared programs with Rust and
checks the installed counter and scanner bytes. The historical outputs
supply comparison data. [Proof scope](proofs.md) varies by artifact. Lean also
proves TodoMVC model invariants (unique, never-reused task IDs) over the
Aeneas translation of `src/todo.rs`.

| Milestone | Status and scope | Acceptance check |
| --- | --- | --- |
| **1. Reproducible CI** | Landed. The pinned Linux workflow runs the full suite from a clean checkout. See [CI.md](ci.md). | Clean checkout installs pinned toolchains, runs every existing proof/test including translation-validation mutations, and reproduces tracked proof artifacts. |
| **2. Verify the real compiler mapping** | The checked `u32` addition case uses Lean-generated bindings verified during the build. See [EMISSION-PROOF.md](emission-proof.md). | Routing addition to subtraction fails the Lean proof. The standalone fixture exercises the mapping through Charon, the Rust emitter, and JavaScript. |
| **3. Scalars and branching** | The first slice covered `bool`/`u32` equality, short-circuit Booleans, and `u32` matches. Define evaluation order, integer width, overflow, and panic behavior before further arithmetic. | Lean checks modeled equality, short-circuit behavior, and arm selection. Native/JS fixtures compare branching and panic behavior. |
| **4. Streaming Markdown scanner** | The first [scanner slice](scanner.md) counts line-start single-hash heading markers. It drives loops, `break`, `continue`, borrowed bytes, and checked indexing. Add enum state, `Option`, and `Result` when the scanner requires them. | Check native and JS parity across chunk boundaries, prove the phase invariant through Aeneas, and track generated output size against handwritten JS. |
| **5. Text, collections, and browser bindings** | The [TodoMVC slice](todo-demo.md) compiles the model, view and controller from Rust and uses a small typed DOM crate with nullable lookups and listener cleanup. General UTF-8 offsets, richer DOM APIs and compiler-wide type preservation remain open. | Native/JS parity, Chromium TodoMVC and npm interop, and Lean-generated host guards matched against the actual LLBC signatures. |

## Exit criteria for broader support

A feature needs a stated target and ABI, linked declarations, native agreement
on normal and failing executions, targeted refusal tests and a precise account
of what Lean checks. A library needs its whole public interface checked before
it counts as an unsliced success. A source-level async proof needs more than
proofs of the generated synchronous machine. It must also connect the Rust
future and its destruction paths to that machine.

## Shared Core/Oxc conformance target

The original target is the frozen public behavior of the existing emitter
at PR 6's base. The [shared conformance inventory](../emitter/SHARED-CONFORMANCE.md)
tracks LLBC and Aeneas support, including scalar operations, control flow, records,
byte slices, loops, collections and host bindings. The [retirement inventory](../tools/retirement.json)
covers 148 interfaces and 18 complete modules. Preserve accepted inputs, deliberate
refusals, TypeScript declarations and observable behavior across the
permitted profiles. That inventory has a fixed scope. It cannot establish
compatibility with every new feature in the default emitter.

The browser build publishes the shared counter, scanner and TodoMVC modules.
`JS_BACKEND=shared` is the only supported build setting. The separate
`legacy-reference` binary is a test oracle. Track output size and throughput
in [benchmarks](benchmarks.md) alongside native and browser replays.
General source-to-Core and Core-to-JS preservation, compatible resource
limits and removal of Python verification tooling remain separate goals.

## Reducing verification time

Use [focused checks](ci.md#fast-development-feedback-and-timings) during an edit.
Batch syntax groups and independent model checks with up to two workers. Lake
rebuilds local checker dependencies as needed. Every selected certificate gets
fresh extraction, generation, kernel checks and mutation tests. The full gate
keeps its own fresh proof stage.

The older PR #74 worker experiment remains separate. It compared a bounded
worker pool against serial artifacts on one machine. Require the same evidence
and measure time and peak memory on the target runner before increasing
parallelism or changing the scheduling of further proof families.
