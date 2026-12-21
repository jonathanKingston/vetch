# Unchanged scanner through shared LLBC/Core/Oxc

The browser build compiles `src/scanner.rs` through `scalar-unit-emit llbc`
with the shared backend’s `compact-control` feature.
The source is unchanged from production baseline `ad0c844`: SHA256
`79ccca1eefe5eaa010bd687c1219b8e9028bcf3c4a43993cec337917536caf77`.
The installed `dist/scanner.mjs` must match the compact LLBC replay.
The older scanner is retained under `target/legacy-reference/dist`
for differential checks. Historical runs below used that comparison
module as the shipped baseline.

## Changes consumed by this workload

- Core has a read-only `ByteSlice` value, shared copies, length returning the
  unit's explicit `usize`, and checked indexing returning `u8`. The interpreter
  checks the full index before converting to a host index. Record fields and
  aggregate literals cannot contain borrowed views.
- LLBC recognizes the linked foreign slice-length and usize SliceIndex
  declarations by their complete supported signatures, generic/trait/impl
  metadata and call shape. Unsupported unused foreign candidates do not block
  the module; demanded malformed candidates, including dead-source calls, refuse.
- Shared fat-pointer reborrows check metadata against the same typed base.
  Element references are erased only for a unique index producer immediately
  followed by its dereference copy, with original-body occurrence checks.
  The index intrinsic's precise singleton-UndefinedBehavior unwind is handled
  only in that intrinsic; ordinary calls retain their existing restrictions.
- Typed U8 switches use the existing common integer-switch plan. Tag widths,
  ranges and original/dead source metadata remain checked. The consumed U8
  feature has separate genuine host64 and Wasm32 acceptance; those are not
  scanner-through-Wasm backend measurements.
- Oxc builds the complete scanner module. Closed AST operations implement the
  existing `instanceof Uint8Array`/ordinary-length public policy, fixed `length`
  access and opaque checked indices. The passed view is retained without a copy.
  Full-width bounds precede lossy BigInt conversion and indexed reads. Existing
  public usize normalization and constant-bound index operations are unchanged.
- Generated TypeScript uses a Uint8Array parameter and numeric result fields.
  Only the exact supported anonymous byte-slice lifetime positions are admitted;
  ordinary generic local-call restrictions remain. Public byte-slice results,
  slice-valued record fields, mutable references and
  general Vec/array/string storage are outside this feature.

These are generic typed primitive operations, with no scanner/function-name
recognizer. The reduced Rust-test LLBC fixture is explicitly derived; acceptance
also consumes the complete recorded extraction of the unchanged Rust source.

## Recorded validation, kept as separate cohorts

The frontend checkpoint `001d6a4` generated scanner module SHA256
`2669b510fcd70c4b332f495d15311086a61dc5ed31d53a9aef628641505f39ce` and
declarations SHA256
`bc2d13f66da3fa2db73b08fc9534a995baf74523fb9e3a7603bd119228d2b881`.
Its complete input LLBC SHA256 is
`0f43d8e3dbfb5a6c4177c89834d9f11b2fd6d29c1ff1f16d18e66e0e4ae13503`.

1. The frontend's focused cohort compared 300 native/Core/generated-JS cases,
   including four panics. A report-only controller finalization error occurred
   after all three processes succeeded; retained raw streams were independently
   finalized. Earlier compile/test failures are retained too.
2. The root history cohort compared 4,247 complete chunk histories against the
   unchanged native Rust and legacy emitter, then checked 6,526 reached individual
   transitions with the Core interpreter. Intermediate request states came from
   the legacy emitter; they are not independent native intermediate-state proofs.
   Strict TypeScript and public boundary controls passed.
3. One fresh Chrome158 correctness document passed that history corpus and
   boundaries. No timing/performance or complete browser-suite claim is made for
   this focused run. Subsequent freshness/hash/SameValue hardening passed its own
   separately retained cohort and does not retroactively alter these checks.
4. The combined compiler checkpoint `457a441` passed 218 Rust test executions
   across four crates (50 tooling, 47 Core, 28 backend, 93 emitter), including
   compile-fail doctests and duplicated shared-module executions. All four strict
   all-target Clippy checks passed. The first combined attempt caught a duplicate
   constructor introduced while merging equivalent histories; restoring the
   exact previously tested constructor fixed it. Failed attempt01 is retained.
5. All fourteen focused Std-only model modules kernel-checked in a fresh temporary
   directory at this checkpoint. `CoreByteSlices.lean` adds seven pure sharing,
   bounds and conditional-conversion facts without custom axioms or sorry. Their
   source is also included additively in the mandatory full build/model registry.

6. The later `2fa75b0` cohort freshly built the backend/emitter/native control
   and re-emitted the same retained pinned LLBC. All 34 backend executions and
   strict lint passed; 4,247 histories, 6,526 legacy-state Core transitions, strict
   TypeScript and eight changing-length controls passed in Node and a fresh
   Chrome158 document. The emitted scanner now has only its entry and source-loop
   length observations. Declarations stayed byte-identical. The controller/caller
   binds a fresh nonce, current inputs and all nine published artifacts. This
   closes the two observed getter regressions, without claiming all exotic/global
   JS behaviors or general native representation preservation. Twenty-two
   CoreScalar, the old seven byte-view and four new bounds-reuse ledgers checked
   freshly; a recorder-name mistake in the first attempt was retained as failed.
   The final small backwards search follows unique edges and exact U32-derived
   aliases, with conservative fallback; no new Core/AST escape hatch was added.

Raw local evidence is retained at `/private/tmp/scanner-combined-rust-02`,
`/private/tmp/scanner-combined-models-01.log`,
`/private/tmp/scanner-shared-history-01`, `/private/tmp/scanner-shared-browser-01`,
and the task-owned external scanner-frontend-acceptance-03 directory.
The complete combined Linux merge gate is a merge requirement; focused results
do not substitute for it. GitHub creation/dispatch HTTP500 responses are
infrastructure failures, never passing runs or proof rejections.
All existing scanner shape/size/order checks and all other full-gate checks stay.

## Aeneas frontend and cross-frontend parity

The same unchanged Rust scanner also compiles through `scalar-unit-emit aeneas`.
The Aeneas frontend recognizes read-only byte slices, length and checked element
reads and lowers them into the same Core operations. Its pointer-dependent input
requires a single 64-bit Charon source target and a 64-bit Lean runtime. The
versioned header refers to the exact LLBC and Lean source bytes and appears in
the JSON byte certificate. The Rust decoder checks the supplied artifacts again
before admitting target-dependent values. This operational check complements
the pure Lean width facts, which state their width assumption explicitly.

The focused source cohort at `81e16aa` checked two callee claims, two source
claims and the whole JSON byte claim on the actual scanner. The later runtime
cohort at `38aad13` rebuilt the emitters and native oracle, and re-emitted each
frontend from its retained source inputs. Each lane passed 4,247 complete
histories, 6,526 Core checks using legacy-supplied transition states, eight
changing-length controls and strict TypeScript. Independent fresh Chromium
processes passed both sets of runtime artifacts. This second cohort reused the
source inputs and did not rerun the Lean certificate.

The first Aeneas output repeated the length observation because its guard and
get were separated by functional binds. The shared backend now traces the
widened index and the length of the same view through unique predecessor edges
and pure transfers. A successful trace reuses the existing checked numeric
index and avoids a second length read. Unproved cases retain the dynamic check.
The accepted LLBC module and declarations remained byte-identical in the
cross-frontend runtime cohort.

Source and byte claims, metadata refusals, runtime parity and browser checks
have distinct jobs in the full gate. The gate uses the staged legacy scanner as
the public boundary comparator and checks the frontend identity in the receipt.
The installed browser scanner and declarations must match the compact-control
LLBC replay byte for byte.

## Proof scope and remaining workload milestones

The new model proves pure list-view facts. It does not prove the actual LLBC
recognizer, reference-erasure plan, Core validator/interpreter, heap/alias model,
native JavaScript representation, Oxc or printer/minifier bridges. Operational
input hashes and behavioral parity are evidence, not extraction preservation.
JavaScript's exotic objects, globals and mutable/detachable backing stores remain
part of the existing public policy rather than a stronger newly proved ABI.

The [conformance inventory](SHARED-CONFORMANCE.md) tracks the separate
LLBC and Aeneas TodoMVC checks and the remaining admission and proof
limits. Native Rust Wasm controls are independent of the Core backend.
Python validation tooling remains separate from
the Rust/Lean/Oxc compiler implementation.
