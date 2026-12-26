# Aeneas TodoMVC browser root probes

## Original browser application

The opt-in checked assembly emits `mount`, `on_event` and `unmount` in one
Core/Oxc module from the original pinned TodoMVC source. The JavaScript uses
the original checked DOM host module. The [browser build](../tools/build.sh)
installs the revised application from the shared LLBC/Core/Oxc path.
The original application is a separate pinned comparison.
[Original source pin](../tools/fixtures/original-todo-revision)

The repository verification covers the production application and the pinned
LLBC application. The retained Aeneas application checks run separately with
the original extracted Lean and LLBC, the kernel-replayed mount closure, and
the checked event roles. The mount fixture reads its Rust model from the
archived original source so the stored certificate can verify its exact bytes.
[Retained verification driver](../tools/verify_aeneas_todo_retained.sh)

The sections below record the intermediate frontend probes and their refusal
conditions.

The probes reuse the checked `TodoDom` module from the unchanged browser Rust
extraction, with the pinned Aeneas Lean printer repair at
`fe27db2b1e1a03cd27c92d279b0c44665d74ef56`. The replay checks the source,
LLBC and imported object hashes against the retained generation receipt.

The standalone exporter hits its 4 GiB interpreter cap on this module.
The focused driver calls `AeneasExport.fromEnvironment` in a Lean command
that has already imported `TodoDom`. Both drivers use the same exporter
logic. The generated certificate still independently checks source, callee
and exact JSON bytes.

The ordinary closed-call probes and the prior proof-only modes refuse
`Option Aeneas.Std.U32` in `App.editing`. Add the
`--private-optional-u32` suffix after the other private flags to enable the
checked option type, constructors, parameters and record fields. This
requires the `--private-product-results` envelope, which the public emitter
and checker refuse. The proof covers `None`, `Some(0)` and `Some(u32::MAX)`,
a closed call, a private record update, and wrong-width and malformed
witnesses. Option matches and other payload types retain their refusals.

With the option flag enabled, the three roots reach different boundaries.

- `mount` reaches the `Option TodoMvcModel.todo.Snapshot` binding from
  `dom_read_json`. The direct host probe refuses the opaque declaration.
  This is the shared optional snapshot host return.
- `on_event` reaches `Aeneas.Std.core.result.Result TodoMvcModel.Action Unit`
  at action conversion. Enable `--private-enum-result` after the other private
  flags to produce this returned value. The unchanged `Action::try_from`
  now passes Lean source, callee and exact-byte checks for discriminants
  zero through six and the `Err(())` fallback. `on_event` reaches the
  typed `Ok`/`Err` match. Add `--private-enum-match` after the other flags
  to select the nested fieldless `Action` arm using its checked U32
  discriminant. This follows the shared Core unsigned switch order. The
  discriminant is saved before selection, and only the selected arm runs
  with the original locals. The matcher derives all cases from the original
  closed constructors and masks Lean's implementation thunks.
  Without literal support, unchanged `on_event` reaches
  `TodoMvcModel.add` and refuses `toStr ".new-todo"`. Add
  `--private-str-literals` after the other flags to admit the exact pinned
  `toStr` call with a closed source byte-length proof. The artifact stores
  the UTF-8 bytes and reuses the borrowed `Str` value. The unchanged
  `on_event`, `add`, and `target_id` probes then reach
  `Option TodoMvcModel.js_dom.Element`. Add `--private-optional-record`
  after the other flags to certify flat nominal optional records, their
  constructors, and a match with a typed Some payload and masked None thunk.
  The original `optional_element` conversion passes source, callee, and
  exact-byte checks. Its separate Core proof covers the zero sentinel and
  preserves `u32::MAX`.
  With that flag, `on_event` reaches the inner `Option<U32>` match in
  `change`. Add `--private-optional-u32-match` after the other flags to
  use the same typed Some and None binder checks. The existing Core option
  codec preserves the full payload, including zero. Unchanged `on_event`
  and direct `add` reach the opaque `String::as_str` declaration.
  `change`, `target_id`, and `Event::closest` reach the opaque
  `dom_closest` host declaration.
- Direct `click` reaches a `usize` value. The private text and vector modes
  can be combined with the retained 64-bit source target. This moves
  `click` to `Vec.len`, then to the original polymorphic `Vec.index` on
  the owned task vector with vector length enabled. Add
  `--private-vector-index` as the last suffix to recognize the exact pinned
  `SliceIndexUsizeSlice` instance. The source evaluator keeps the whole
  index through the bounds check and returns the selected encoded element.
  Lean connects this evaluator to the shared owned-vector lookup and its
  bounds failure. The unchanged `click` now refuses the opaque
  `TodoMvcModel.alloc.vec.Vec.remove` in the same loop.
- `unmount` first reaches `Aeneas.Std.Usize`. With the existing verified
  source-target path and the retained 64-bit LLBC metadata, it reaches
  `Vec.len` on `App.listeners`. The `--private-vector-length` suffix enables
  that read for already typed vectors under the existing source-target
  gate and private envelope. The listener fixture links the lowered
  operation to the extracted length and the shared Core model, including
  the source width bound. With the flag, unchanged `unmount` reaches the
  opaque polymorphic `TodoMvcModel.alloc.vec.Vec.remove` in the loop body.
  The direct listener-removal probe still reaches the opaque host call.
  The pinned Aeneas backend at `7d2dc3990a5947c7769da8ef5e16c028fc49b592`
  and the checked shared Core integration at
  `1036a56d6d4114c0fe23261ca6ccad43025ef037` supplied no corresponding
  verified removal behavior. The original `Vec::remove` declaration and
  the retained write-before-host-failure boundary remain in force.

The separately probed `TodoMvcModel.todo.new_model` passes the source,
callee and byte checks against the same `TodoDom` module. The editing
fixture connects the typed Aeneas value for the actual `App.editing`
field to the existing `CoreOptionalU32` proof through identical
32-bit payloads.

## Conditional Event::closest certificate

The retained LLBC declaration for `js_dom::dom_closest` takes a U32
event handle and a readonly `&str` and returns a U32. The replay joins
that declaration to the authorized BrowserBoundary table and its checked
`./dom-checked.mjs` export. The regenerated host JavaScript matches the
retained bytes, and its imports and signatures match the authorized table.
The shared LLBC emitter reaches the storage-plan refusal for `target_id`
with those bindings and rejects a forged result schema during host
capability resolution.

The Lean certificate states an explicit premise relating the observed
checked host response to the original opaque Aeneas declaration. It
unfolds the real `Event::closest` wrapper, uses the existing UTF-8 decoder
and ordered Core host model, and checks the zero sentinel and nonzero
handle identity. The ordered host result retains the original exception
and post-call state. The source projection carries the Aeneas error class
supplied by the premise. The exporter still refuses the opaque callee.

The pinned Aeneas library supplies no checked body for the retained
`String::as_str` axiom. The shared LLBC route recognizes the separate
`string_as_str` diagnostic item and checks its shared loan and call
shape. Its owned-text proof supplies no equation about the opaque
Aeneas constant. The unmount proof unfolds the actual loop condition and
checks that failure of `Vec::remove` skips unlisten, and that unlisten
failure skips the functional continuation. These statements leave
the opaque removal result and public write-before-failure contract
under their existing authority.

## Conditional mount storage read

The storage replay joins declaration 138 in the retained LLBC to
`TodoMvcModel.dom_read_json` and its authorized BrowserBoundary entry.
It checks the original mount key `todos-rust-llbc` byte for byte, plus the
nominal IDs and field types of `Option<Snapshot>`, `Vec<SavedTask>`, and
the String title. The LLBC emitter rejects a forged task field type during
host capability resolution. The authorized table passes that resolution
and reaches the private storage-loop lifetime/effect refusal for this
pinned emitter revision.

The Lean theorem uses the original `mount` equation to recover the
continuation after the storage read and the restore-or-new branch. An
explicit premise relates the opaque Aeneas declaration to an observation
of the checked browser wrapper. A schema-valid observation maps to a
typed Snapshot with the original version, next ID, row order, completed
flags, and title bytes. Null or a recovered invalid payload maps to
absence. The Core host step retains outward exception identity and
post-call state. A read failure skips restore and route, and a restore
failure skips route. The real restore guards and the empty collection
step have their own checks.

The same-workload host replay covers missing storage, malformed JSON,
storage and parse exceptions, invalid shape and text, and the checked
wrapper's distinction between recovered TypeError and outward
exceptions. It observes the original payload, tasks array, and row
objects. A controlled getter can expose a different array on a later
read, so a typed owned snapshot still requires an authorized coherent
payload observation that preserves getter and failure order.

The unchanged Aeneas `mount` still refuses the non-flat
`Option<Snapshot>`, and its direct storage declaration remains opaque.
With the verified 64-bit vector-index modes, the unchanged `todo.restore`
reaches opaque `String::as_str` on the nonempty path. The conditional
proof and the replay are in `tools/fixtures/AeneasTodoMountRead.lean` and
`tools/aeneas_todo_mount_read.mjs`.

## Conditional String view

The pinned Rust `String::as_str` borrows the vector's byte slice and uses
String's UTF-8 invariant. The retained app and the fresh Rust fixture
carry the same Charon diagnostic item and readonly signature, with one
late-bound region shared by the receiver and returned view. The fresh
call's LLBC records the receiver reborrow, the view's pointer metadata,
the local consumer, and the storage ends. The escaping Rust control
retains the outgoing borrow. The shared LLBC view planner validates
those facts and rejects loans that outlive their source owner.

At Aeneas `7d2dc3990a5947c7769da8ef5e16c028fc49b592`, the generated
builtin table maps the owned type to Lean `String`. The borrowed value
is `Slice U8`. The ordinary extraction leaves the method opaque.
Including the method with pinned Charon exposes its Rust body. Aeneas
then fails in `alloc/src/raw_vec/mod.rs` at the raw-vector pointer cast
and generates a partial definition with a proof placeholder.

The private Lean fixture checks a bounded candidate against the pinned
UTF-8 slice construction. It certifies the original fresh caller and
consumer under an explicit equality for the opaque source call. The
byte controls cover Unicode, NUL, empty input, mismatched bytes, and
invalid UTF-8. The checked failure order includes arithmetic before the
view, failure at the view, and failure in the consumer. In the actual
nonempty restore step, an observed failure while borrowing the first
title propagates before trim and the model update. In the real `add`
wrapper, a view failure after the observed host reads skips the model
update and the subsequent field write.

The unchanged `todo.restore` and `on_event` exporter probes still
refuse at the opaque declaration. An executable bridge needs a verified
binding for the exact inherent method and its shared loan, or a
successful pinned translation of the raw-vector path. The test fixture,
including the partial-translation refusal, is replayed by
`tools/aeneas_todo_owned_view.mjs`.

## Conditional Vec::remove certificate

The retained listener loop and both task deletion paths in `click`
call the same opaque `Vec::remove` with their own nominal element types
and the standard Global allocator. The pinned Aeneas library provides checked indexing
and insertion. The native Rust removal delegates to `try_remove`,
checks the full index against the old length before touching storage,
moves out the original element, shifts the suffix with overlapping
copy, and then shortens the vector.

Including only the original method in the pinned Charon extraction
makes Aeneas fail with “Can't copy a mutable borrow” at the
`try_remove` call. Including both original bodies also fails in
`Vec::len` at the original length field read, before the unsafe shift
can be verified. Both failed translations emit partial files with proof
placeholders. The executable prerequisite is a checked binding for
the original method or a successful proof of the receiver borrow,
length, and raw copy path.

The conditional Lean fixture uses the shared full-width lookup for the
removed element and checks the ordered prefix and suffix. It unfolds
the real unmount step to establish removal before unlisten, including
failure before the consumer. It also checks that a completed task uses
the observed updated vector, that an open task advances without
removal, and that cleanup failure skips `click`'s `apply` call. A
controlled failed consumer retains the shifted state in the existing
Core host-step model. Native Rust separately checks the original
container and backing storage across successes and failures.

The replay checks the existing LLBC unmount receipt and its exact
outputs for the same retained input. That authority is scoped to
remove-first on a captured writable field. Both unchanged Aeneas
root probes still refuse the opaque declaration.

## Standard-library linkage

The pinned translator takes the `Vec::len`, `Vec::push`, and trait
index entries from the generated `src/extract/ExtractBuiltinLean.ml`
table. Lean's `rust_fun` registration comes from
`backends/lean/Aeneas/Std/Alloc/Vec.lean`.
`backends/lean/AeneasExtract.lean` regenerates the table from the
imports of `Aeneas`. The OCaml translator builds in that table.
The length entry is total, and the vector entries filter out the
allocator type parameter. The index entries keep their typed slice
index instance. This registry is separate from the project exporter's
recognizers and source equivalence checks.

The split-file replay binds the existing approved Rust
`String::from<&str>` declaration to the exact
`AeneasBorrowedText.toOwned` definition. The fresh Rust caller keeps
its generated bytes, gets a source, callee and exact-byte certificate,
and executes through Core and Oxc. The replay rejects an altered Rust
annotation, a wrong Lean signature, and a compiling same-signature
body outside the approved binding. The sibling `String::as_str` stays
opaque in `FunsExternal`; the ordinary exporter refuses that foreign
owner. Merely supplying a Lean definition in the split file leaves the
owner check in force unless the exporter recognizes the exact model.

For a new builtin on the standard route, the smallest registration
sites are `Aeneas/Std/Alloc/String.lean` and
`Aeneas/Std/Alloc/Vec.lean`, followed by registry generation and an
isolated translator rebuild. The exact String binding needs the
shared `&String` to `&str` UTF-8 view, its byte-width condition and
loan provenance. The exact Vector binding needs the allocator-erased
`Vec<T> → Usize → Result (T × Vec<T>)` effect, full-width precheck, the
original removed element and ordered remainder. A checked binding still
requires source authority and an exporter recognizer that certifies the
original caller. The pinned extraction failure receipts record the
unsafe source paths for both methods.

The unchanged `todo.set_all` is an independent source path. Its first
refusal is the local `Task → Vec<Task>` writeback closure from the
registered `Vec::index_mut`. Lean checks the original in-bounds loop
step against the linked mutable index definition and its `Vec.set`
writeback. That proof identifies a local, single-use update boundary
while leaving the shared public mutable ABI with the LLBC route.

## Vector length checks

The genuine Rust fixture checks scalar and record vector lengths and a
closed call with an internal `usize` result. The proof-only exporter
retains the public `usize` result refusal. Exact source and callee
equations and exact JSON bytes specialize to the admitted vector types.
The model checks the pointer-width bound without narrowing the count to
`u32`, and the malformed controls reject the wrong vector tag, nonvector
witness and invalid record payload.

The replay hashes the exact LLBC and generated Lean bytes before export.
Lean's existing target loader checks the profile, target identity and
artifact sizes. False widths, target identity, artifact size and stale
header bytes have separate controls.

## Private action conversion

Rust's inner `Result<Enum, ()>` represents a returned value. Aeneas's outer
effect result still carries evaluation failure separately. The fixture tests
both Rust constructors, the enum layout and unknown tag refusals,
and a wrong tag whose bytes agree with the altered program.
The exported Rust matcher checks both extracted branches, the exact
`Ok` payload and the early `Err` return. It preserves a checked arithmetic
failure before the match. Malformed resolver witnesses are refused,
including a wrong nominal layout and an unknown U32 tag. The replay also
rejects a forged successful branch whose bytes agree with the altered
program. The `--private-enum-result` flag retains the private envelope and
the refusal of enum-result parameters. The nested Rust fixture checks nonordinal
tags and failure before and inside the dispatch. It also rejects a
byte-coherent call to the wrong branch. The separate fieldless fixture
exercises the new node without an inner Result in the artifact, including
refusal by both public consumers.

## Private borrowed literals

The fresh Rust fixture uses an empty literal and a literal containing
non-ASCII UTF-8, a quote, a backslash, and NUL. It uses the retained
printer repair already checked against the unchanged browser extraction.
Lean checks the original literal and its bound, the source and callee
equations, and the exact encoded bytes. A changed NUL byte fails the
byte witness. Changing the source witness and artifact together still
fails the source equation. A borrowed string result remains refused at
the root, and both public tools refuse the private literal artifact.

## Private optional records

The Rust fixture keeps an ordinary Some with a zero field distinct from
None and from the separately verified sentinel conversion. The matcher
checks the nominal layout, field count and field types before transferring
the payload to the Some arm. The None arm takes the saved fallback.
The focused kernel replay rejects a wrong nominal, malformed fields,
stale bytes, and a wrong payload with matching artifact bytes. Optional
record parameters and record fields retain their separate decoder and
lowering refusals. Both public consumers refuse the private artifact.

## Private optional u32 matching

The Rust fixture selects Some with an exact zero or maximum payload,
returns a saved value on None, and preserves checked arithmetic failures
before and inside a selected arm. The exact source and byte checks
reject a forged Some arm that returns the fallback. Both public
consumers refuse the private artifact.

## Focused replay

    node tools/aeneas_private_optional_u32.mjs STAGE BUNDLE LEAN EMITTER CHECKER
    node tools/aeneas_private_action_result.mjs STAGE BUNDLE LEAN EMITTER CHECKER
    node tools/aeneas_private_vector_length.mjs STAGE BUNDLE LEAN EMITTER CHECKER CORE_VECTOR_LENGTH_LEAN
    node tools/aeneas_private_str_literals.mjs STAGE BUNDLE LEAN EMITTER CHECKER CHECKED_BROWSER REPAIRED_AENEAS
    node tools/aeneas_private_optional_record.mjs STAGE BUNDLE LEAN EMITTER CHECKER
    node tools/aeneas_private_optional_u32_match.mjs STAGE BUNDLE LEAN EMITTER CHECKER
    node tools/aeneas_todo_browser_roots.mjs STAGE BUNDLE LEAN CHECKED_BROWSER LLBC CORE_OPTION_LEAN CORE_VECTOR_LENGTH_LEAN CORE_OPTIONAL_RECORD_LEAN CORE_VECTOR_INDEX_LEAN

STAGE contains the updated `ExportAeneasScalar` object and its pinned supporting
proofs. CHECKED_BROWSER points to the retained `TodoDom`, its manifest and
completion receipt. CORE_OPTION_LEAN points to the existing
`proof/CoreOptionalU32.lean` from the shared TodoMVC integration. The final argument points to its
`proof/CoreVectorLength.lean`. The remaining optional arguments are
`proof/CoreOptionalRecord.lean` from the shared branch and
`proof/CoreVectorIndex.lean` from `faf5a97008ca3f70ee9bada567ce46a2f90e2e90`.
REPAIRED_AENEAS is the retained translator whose hash matches the browser
generation manifest. The replays produce local receipts, including the exact root diagnostics and a rejected
constructor byte mutation. These checks cover private source and artifact
evidence. Browser execution remains a separate gate.
