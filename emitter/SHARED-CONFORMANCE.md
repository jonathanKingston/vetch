# Shared-backend workload and conformance inventory

Production continues to use the existing emitter. Shared paths are opt-in.
Workload success, complete admission/boundary conformance, Python-tooling removal,
and general formal preservation are separate milestones.

The [shared LLBC compatibility inventory](../tools/retirement.json) records
whole modules and individually selected exports for 18 existing positive
fixtures. Its [driver](../tools/verify_retirement.mjs) requires the production
export list, a matching JS and TypeScript interface on each admitted selection,
and an exact, ordinary failure with no artifacts for each documented gap.
The five additional negative fixtures must stay rejected. Keep those separate
from supported programs awaiting implementation. Move an item to the emit
group with its semantic checks. A successful import alone establishes no
behavioral equivalence. The full gate saves hashes and diagnostics in
`target/retirement-*/report.json`.

The ordinary flagless `scalar-unit-emit llbc` selection yields 148 of 148
individual interfaces and 18 of 18 whole modules. When the scalar admission
refuses an unhosted module, the command tries two existing routes in order and
emits the first that admits it: the [checked live payload route](../LLBC-LIVE-PAYLOADS.md)
for modules whose selected roots use local payload enums, tuples or `Result`
(it keeps the existing emitter's repeated observations), then the standalone
external-view route for exported mutable record roots such as TodoMVC's
(identical bytes to `--host-bindings` with an empty table plus `--wire-views
--external-views`). Everything the scalar admission accepts keeps its bytes,
and a module every route refuses reports the scalar refusal. Across separately authorized profiles
the same fixtures reach 148 of 148 and 18 of 18. The [reviewed three-argument
package and fixed language cohorts](../tools/cli_equivalence/inventory/README.md)
use separate invocations and authority. These counts measure emission and declaration compatibility.
The standalone live Todo checks use separate external authority and stay out
of the ordinary root count.

* The [browser counter replay](../tools/verify_shared_counter.py) serves
  the original browser files and pinned npm formatter. Only the two
  shared modules and their declarations enter its dist directory. The
  [counter certificate](../proof/generated/SharedLlbcCounterArtifact.lean)
  covers the emitted update functions. The host has separate typed import,
  native, bounds, error and browser checks. Its reviewed
  [import policy](../counter-host-bindings.json) must agree with the
  production binding names. Untyped bindings remain insufficient.
* [Unsigned word operations](../tools/verify_shared_words.mjs) cover twelve
  exports, including checked multiply, division, remainder and shifts. The
  [integer lemmas](../proof/LlbcWords.lean) assume the stated rounding
  properties.
* [Signed and float operations](LLBC-SIGNED-FLOAT.md) include all 30
  signed/float exports, seven signed word exports and both signed generic
  selections. Their [differential](../tools/verify_shared_signed_float.mjs)
  uses the full module in each case.
* [Integer method checks](../tools/verify_shared_methods.mjs) cover all 23
  wrapping and checked u32 and i32 exports. Checked operations produce private
  Option values. A separate sentinel consumer distinguishes zero from absence.
  The [arithmetic models](../proof/LlbcMethods.lean) do not verify the printer
  or the identity of Charon's standard library declarations.
* [Loop panic checks](../tools/verify_llbc_loop_panic.mjs) reuse all eleven
  Rust loop roots. They pin production bindings, modules, declarations and
  runtime from `3769bd9c`. Charon can place a witnessed literal panic inside
  the loop or at its break destination. Both edges must be terminal and have
  silent cleanup. A separate [delayed panic](../tools/verify_llbc_literal_panic.mjs)
  distinguishes overflow from an explicit trap inside Core. The [loop
  model](../proof/LlbcLiteralPanic.lean) preserves bounded observations given
  identical continuing edges. It assumes the witness checker and CFG builder
  identify those edges correctly.
* [Private record branches](../tools/verify_shared_branching.mjs) exercise
  the effectful match subject, returning and panicking arms, and short-circuit
  calls. The [join model](../proof/PrivateScalarExits.lean) intersects only
  paths that continue. It assumes the storage and loan checks succeed.
* [Generic calls](../tools/verify_shared_generics.mjs) cover twelve exports
  together, including bounded specialization, local trait dispatch and private
  immutable receivers. The [source equations](../proof/SharedGenerics.lean)
  assume silent repeated reads. The signed checks cover the other two roots.
* [Live record updates](LLBC-PUBLIC-COLLECTIONS.md) exercise two conditional
  updates under explicit external admission. Standalone dispatch, edits and
  readonly snapshots remain separate gaps.

| Workload | Observed status | Next actual blocker / acceptance |
| --- | --- | --- |
| Unchanged `src/scanner.rs`, LLBC/Core/Oxc | Compiles; separate 300-case and 4,247-history cohorts pass, including native/Core/legacy/JS comparisons, TS and one fresh browser document | The observed changing-own-length gap is fixed by conservative dominating-bound reuse; eight Node/browser controls and a separate fresh 4,247-history cohort pass. Complete combined gate/publication remain required, with broader boundary/edge coverage still distinct. |
| Same scanner, Aeneas/Core/Oxc | The unchanged scanner exports and lowers through Core/Oxc on its explicit 64-bit source target. Its source and byte certificate checked in one cohort. A separate runtime cohort passed all 4,247 histories, 6,526 Core transitions, eight getter cases, strict TypeScript and Chromium. | Run the combined source, provenance, behavior and browser gates on the integration tree before merging. The Rust-to-extraction and Core-to-JavaScript proof bridges remain open. |
| Unchanged `src/todo.rs`, LLBC/Core/Oxc | The plain shared CLI emits `new_model`. Seven other individual roots and the whole eight-export module still refuse. | Plain public reference admission and storage operations remain open. Track external-view tests separately. |
| Original browser TodoMVC, LLBC/Core/Oxc | The three original Rust exports compile together from the revision in [the fixture pin](../tools/fixtures/original-todo-revision). The [pinned gate](../CI.md) compares freshly emitted output with the existing emitter in Chromium and checks the declarations. | The revised production app remains on its separate existing path. |
| Revised browser TodoMVC, LLBC/Core/Oxc | The [two-export fixture](../tools/verify_revised_app.mjs) compiles unchanged mount and unmount with seven private callback targets. It checks repeat JS and declarations, strict TypeScript, the real browser replay, the renderer and seven [callback histories](../tools/revised-app/checks.mjs) against production. | The registered constructor observes a fresh read-only snapshot before publication. Callbacks retain the mutable App identity. The normalized Lean models assume validated source schedules and codecs. Full translation preservation and performance review are open. |
| Revised browser TodoMVC, Aeneas/Core/Oxc | The [private integration check](../tools/verify_aeneas_revised_source.mjs) regenerates both roots, seven named handlers and the JSON loops. Kernel-checked application roles and teardown drive assembly alongside the original Charon closure. Repeat builds and the separate LLBC build must match byte for byte. The full gate checks strict TypeScript and both revised Chromium histories. | Charon remains necessary for live storage, helper bodies, failing effects and host authority. Standard-library and DOM imports remain assumptions. The private test driver does not expand ordinary Aeneas admission or prove general translation preservation. |
| Unchanged `src/todo.rs`, Aeneas/Core/Oxc | The generated Lean elaborates. `new_model` and `dispatch` refuse with `Vec<Task>` as their first unsupported functional type. | Add the typed owned-vector and composite-record semantics those actual roots require. |
| Original browser TodoMVC, Aeneas/Core/Oxc | The [retained application check](../tools/verify_aeneas_todo_retained.sh) assembles all three exports with no fallback, using checked source, host and closure witnesses for this revision. Chromium replay and all 13 ABI controls agree with the existing emitter. Strict TypeScript and repeat emission pass. | The [pinned CI gate](../CI.md) regenerates the scoped witness set and runs the complete original app. General source and target preservation remain open. |

The real observed scanner exotic-input counterexample uses a view `[35,32]`
with an own length getter yielding `[2,2,0]` and repeating the last value.
The existing optimized scanner returns `{phase:1,headings:0}` after three reads;
the initial shared output throws `Rust panic`. A second `[2,2,2,0]` sequence also
produces differing results. These initial failures are retained. Generic bounds reuse at `2fa75b0` now
matches both outcomes/read counts and six further getter controls. It retains
the existing public policy and failure order; unproved paths fall back to the
original check. This does not establish complete exotic-input coverage.

Remaining existing-emitter coverage includes owned vectors/composite recursive
values; Unicode strings/str; Option/Result data; numeric enums/TryFrom; public
mutable references; nested borrowing, movement, aliasing and failure-state
semantics; host DOM imports and callback lifetimes; and untested admission,
budget, declaration and boundary cases. Fixed private arrays do not establish
Vec, public slice or source-write support. Accepted P production semantics must
stay distinct from the broader G experimental LLBC policies.

Aeneas success projections alone do not establish heap state after a failing
mutation. Effect/state provenance or an error carrying the preceding state is
needed before those mutable operations can be admitted. Target-dependent usize
must come from actual source metadata and an explicitly compatible Lean model,
never the compiler host's width.

There is no shared Core-to-Wasm backend yet. Existing native-Rust Wasm controls
are independent reference controls. Compiler implementation uses Rust/Lean/Oxc;
Python validation/orchestration tooling remains. Small checked model facts,
source/byte certificates and passing tests do not close actual frontend,
TypeFact/alias/heap, JS representation, Oxc printing or minifier proof bridges.

Ready foundations are merged only after their dependency-ready combined tree
passes the full gate. Prepared arrays/storage/reference work stays draft until
its actual consumer and acceptance are demonstrated. Production default changes
also require complete conformance, review and scoped performance evidence.

The pinned original browser TodoMVC LLBC SHA-256 is
`079a2d0fa9c6e0ea2f4b9efd59cfb6d1ddbde3ec854da9b47221b26af444aeba`.
The earlier refusal probes for this extraction remain in
`todo-full-workspace-gap-03`. The completed browser runs are functional
comparisons for the original workload. This inventory reports no timings.

### Aeneas read-only field decisions

`scalar-unit-emit aeneas INPUT SELECTION OUTPUT.mjs --live-products` admits a
flat record of booleans and u32s as the sole argument to each selected root.
For a record containing i32 fields the whole body must directly return
one signed field. Its separate Lean export requires the exact suffix
`--closed-calls --signed-fields`. The signed value has its own typed Lean
constructor. The ordinary Rust document decoder cannot deserialize signed
fields. The live product decoder can supply them to the same Core/Oxc path.
No signed arithmetic, cast, computed signed expression or writeback is
admitted by the field mode.
Only direct field tests and scalar leaves are admitted. Each arm receives the
same receiver. Every function must be exported. The ordinary scalar command
still refuses public record inputs. No Charon companion body is used during
emission.

The [fresh extraction check](../tools/aeneas_live_products.mjs) uses the
actual closed-call exporter and kernel-checks the source, callee and exact
functional document. The CLI consumes a typed document and does not attest
that an arbitrary document came from Rust. The proof checks are separate.
The private Core specialization turns each projection into the existing
nominal field observation, validates both bodies and passes the role table
to the shared Oxc product boundary. A getter may change between the initial
guard and the selected projection. A malformed later value fails the
projection check even where the old emitter returns it.

The [Lean model](../proof/LiveFunctionalFields.lean) proves stable-input
agreement and the branch and failure schedules after the guard. It leaves
the correspondence to the Rust pass and JS printing open. The
[browser controls](../tools/aeneas_live_product_checks.mjs) compare changing
properties and thrown identities. A functional value does not certify the
source borrowing mode or any writeback. This path supplies no mutable
reference, returned alias, host or callback authority.

### Aeneas fresh vector results

The [explicit fresh-vector mode](../AENEAS-TODO-VECTOR-APPEND.md) joins
closed push sequences to shared Core and Oxc. Tests include nominal record
construction, repeated borrowed text, changing methods and a mutated second
operand. Arbitrary vector inputs and mutable aliases remain out of scope.

### Aeneas text at the public value boundary

Use `--closed-calls --borrowed-text` with the checked external definitions
for trim, string conversion and empty checks. Add `--string-choices` for
a separate group of functions that select between two shared string
parameters using one Boolean parameter. The [exporter](../proof/ExportAeneasScalar.lean)
checks this form before writing either artifact. The ordinary exporter
continues to reject public borrowed results.

For both groups select `checked_rust_text` in the manifest and invoke
`scalar-unit-emit aeneas INPUT MANIFEST OUTPUT.mjs --text-values` or
`scalar-unit-check --text-values aeneas INPUT MANIFEST`. This opts into
the same string validation and diagnostics as the production interface.
The [shared projection](src/compilation/string_arguments/choice.rs)
materializes the chosen contents. Both string arguments are still checked
in order. No lifetime, mutable alias or host call crosses the boundary.

The [replay](../tools/aeneas_text_values.mjs) checks source, callee and
exact document claims separately from the Rust decoder and Oxc. The
[model](../proof/AeneasBorrowedText.lean) proves content and byte agreement
for valid decoded strings. These claims do not certify the JS printer.
The linked tests cover the three string programs in their own fixture.
Extraction of the larger `returned_views.rs` with replacement operations
still stops at the upstream Rust Pattern interface.


## Mutable storage and failure-state findings

These come from a bounded storage probe run on 2026-12-09 against the legacy
emitter and a pinned Aeneas extraction (closed PR #57, branch
`feature/shared-backend-conformance-inventory`, `tools/storage-order-probe/`
and `tools/conformance/`). They describe current behavior that any shared
mutable-storage lowering must preserve or explicitly replace.

- **Writes before a panic stay visible.** Legacy JavaScript writes through
  `&mut` record arguments at their source positions, with no rollback. On
  overflow, native Rust (overflow checks, unwind) and legacy JS agreed across 20
  observations: `pair.right = 7` before a failing `increment(pair)` remains 7
  in caller storage, and in `distinct_arguments(first, second)` the write to
  `first.left` remains when incrementing `second.left` panics.
- **Aeneas loses that write order.** Aeneas extracts `write_then_check` as
  `increment { pair with right := 7#u32 } : Result Pair` and
  `distinct_arguments` as returning `(U32 × Pair × Pair)` only on success.
  Its `Result.fail` carries no heap write or updated value. A wrapper that
  copies returned records back at function exit would therefore drop writes
  that native Rust has already made visible when the call fails. Aeneas
  mutable lowering needs original LLBC order and borrow provenance, or an
  explicitly justified restriction, not functional source equality alone.
- **No alias check on public `&mut` inputs.** `owned_public_arg` in
  `emitter/src/owned.rs` validates record and list shapes and passes the
  caller's object through without cloning or cross-argument alias checks.
  Passing the same object as both `&mut` arguments to `distinct_arguments`
  succeeds in legacy JS (`{"left":8,"right":19}`), which Rust itself cannot
  express. This documents existing raw-JS behavior, not a policy; the shared
  boundary must choose one. Getter, proxy, reentrant host and nested-alias
  inputs were not tested.
