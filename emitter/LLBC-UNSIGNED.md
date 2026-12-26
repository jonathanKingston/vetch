# Shared LLBC unsigned scalar admission

The shared LLBC frontend handles unsigned values for the application
compiler and direct compilation units. The original `u8`, `u32` and
`usize` profile covered exact literals, copies, moves, casts and all six
comparisons. This document records that profile and its historical checks.

The application compiler now also admits supported `u64` inputs and
results as BigInt, plus selected `usize` results. The direct unit supports
pointer-width-specific `usize` inputs as well. See the [u64 operations](../tools/u64_ops.mjs),
[checked pointer-width operations](../tools/iterators.mjs) and
[current boundary inventory](SHARED-CONFORMANCE.md).

## Explicit source target

Charon 0.1.343 serializes `translated.target_information` as a target-keyed array.
`target_pointer_size` is measured in **bytes**. Shared LLBC compilation requires
one nonempty target identity with pointer size 4 or 8, maps it to Bits32/Bits64,
and passes that profile to both literal admission and Core unit validation.
Missing, multiple, malformed and unsupported targets refuse; there is no host
pointer-width guess or missing-metadata fallback. Charon `has_errors: true`
refuses. Synthetic decoder fixtures explicitly identify their metadata as
synthetic; they do not establish source-target provenance.

Unsigned literals carry both a width tag and a declared type. Admission requires
them to agree, accepts decimal digits only, parses without floating conversion,
and checks the full source-width bound before lowering. Casts are LLBC
`UnaryOp(Cast(target), operand)` operations and lower to existing Core casts.
This profile covers unsigned casts. [Signed and float casts](LLBC-SIGNED-FLOAT.md) have separate checks.
`Le`/`Ge` are decoded explicitly rather than assuming Charon rewrites them.

## Public boundary and declarations

The existing backend admits primitive u8/u32/usize32 Numbers. usize64 admits
safe nonnegative Numbers or unsigned full-width BigInts, bounds-checks BigInts
before conversion, and normalizes small BigInts to Number. Canonical values use
Number through 9007199254740991 and BigInt above it. Identity, copies and widening
preserve Number `-0`; narrowing uses the backend's typed modulo helpers.

Declarations use `number` for u8/u32/usize32 and `number | bigint` for usize64,
including record fields and results. These TypeScript types describe primitive
representations; runtime guards enforce integer ranges and canonicalization.
Public record parameters remain outside the admitted boundary.

## Original admission limits

The initial profile admitted checked u32 addition and subtraction.
It excluded u8 and usize arithmetic, wrapping operations, usize literal
switches, references, storage and other effects. Separate checks now
cover [byte switches](LLBC-U8-SWITCHES.md), [fixed arrays](LLBC-FIXED-ARRAY.md)
and newer arithmetic profiles.

Before CFG reachability filtering, a typed preflight checks original rvalues
against declared locals. It reuses the ordinary rvalue admissibility checks with
a temporary all-locals environment, discards every temporary instruction, and
resets fresh IDs. This pass supplies no initialization or runtime state to real
lowering. Actual lowering still checks initializedness using its own environment.
Tests cover unsupported arithmetic, malformed literals and casts after a
syntactically divergent loop, plus a real uninitialized-read refusal.

## Evidence and reproduction

```sh
CARGO_BUILD_JOBS=2 cargo test --locked --manifest-path emitter/Cargo.toml --target-dir target/lint
CARGO_BUILD_JOBS=2 cargo clippy --locked --manifest-path emitter/Cargo.toml --all-targets --target-dir target/lint -- -D warnings
CARGO_BUILD_JOBS=2 node tools/verify_llbc_unsigned.mjs /path/to/pinned/aeneas-bundle --require-wasm32 --output-dir target/llbc-unsigned-source
```

The Node orchestration harness freshly extracts `tools/llbc_unsigned_fixture.rs`,
uses the actual emitted target metadata, emits JS and declarations, and runs the
Core reference checker. It preserves full-width decimal observations before JSON
parsing. The separate handwritten Node assertion adapter and Rust native/Wasm
wrappers are validation tools, not compiler templates or interop implementations.
No Python tooling is added.

This current port is prepared on the approved common interface precursor
`56aa07cadede85ca35370d45f31a754918d10a16`. Source extraction, native/Wasm cohorts,
Lean model checks and browser acceptance have **not yet been rerun for this port**.
Initial current acceptance covers emitter tests and strict Clippy only; its
source-bound receipts are reported separately. Generic declarations and diagnostic
argument parsing belong to that shared precursor, not this frontend change.

Historical original #61 (`74eb8ab8d76d156be43c5a920bf077bdd0a0d8a8`) recorded
820 host64 cases and, separately, 718 genuinely extracted wasm32 cases, plus a
17-document full gate. These are historical behavioral evidence for the original
stage, not results measured on this reconstruction. Native32 was not substituted.
The current source harness requires an installed pinned wasm32 target in complete
gate mode; missing targets refuse before builds. CI setup installs the configured
target alongside every existing component. No timing claims are made.

Six synthetic LLBC decoder/admission groups cover metadata, width-tagged bounds,
casts/comparisons, dead unsupported operations, no initializedness leakage and
legacy admission. The current frontend retains the unified original-source
Call/Assign/FakeRead/Storage/Switch preflight and live initialization checks;
synthetic target metadata is labeled and does not establish actual extraction.
The source harness is designed to compare native host Rust or genuine Rust Wasm,
Core, exact integer expectations and generated Node JavaScript in separate
profile cohorts. Its browser and Node assertion adapter is validation code.

[LlbcUnsigned](../proof/LlbcUnsigned.lean) contains eleven abstract laws
for target sizes, literal bounds, casts, canonical equality and order
duality. The focused model runner and the full build check it after
`CoreUnsignedValues`. Its widths are `u8`, `u32` and `usize`. The
[translation checks](../docs/translation-validation.md#the-default-emitter)
for selected `u64` exports have separate source and JavaScript obligations.
Neither check proves the decoder or lowering correct for every LLBC input.

The harness creates a fresh run directory, retains incomplete attempts, and only
publishes canonical modules/declarations after both profile cohorts and the
TypeScript check succeed. The caller binds fresh report bytes to current harness
and output hashes. Missing-target controls require exact exit1, no signal and no
resource failure; stale artifacts never substitute for a fresh run. Publication
is not transactional on I/O failure, and the completed report is written last.

Actual serde decoding, TypeFacts/initializedness/source lowering,
Charon-to-Rust correspondence, native JavaScript arithmetic/conversion and Oxc
printing remain open verification bridges. Behavioral checks and these small
models do not complete Rust-to-JavaScript verification. Generated source modules
remain outside dist under target/llbc-unsigned-source.


## Prepared reconciliation onto the published reuse prefix

This isolated checkpoint merges exact prepared #61
`d44c8fb4dcc54e8dc1f59df7497493c2444ad12a` onto published #87
`d65417a4e44e0685441d269eecd412df49b9377d`. It retains the exact #86 private
interfaces. The sole conflict was the build Node test list; the resolution is
its union. Removing only the two new unsigned test arguments and new LlbcUnsigned
model command restores #87's entire build script byte for byte.

All 44 existing proof files, current reifier/exporter/alias/product sources,
shared single/closed completion APIs and per-request kernels remain unchanged.
All 25 Core/backend contract files are unchanged. Generic requireProcessSuccess
is factored from the existing exact process guards; requireLeanSuccess still
requires its nonempty stdout completion ledger and rejects sorryAx. An exact
text audit preserves every preceding strict negative guard and all positive
completion statements. Removing only the new unsigned hook, browser row and
hash import restores the complete prior verify.py AST.

Preparation passed 85 Node and 52 Python tests plus source/shell syntax and
identity audits. `LLBC-UNSIGNED-INTEGRATION.json` (removed in the December 2026 proof cleanup as no code read it; see git history) recorded this separate preparation
scope. The incoming eleven-law model and unsigned source/native/genuine wasm32/
Core/Oxc/TypeScript/browser controls have not been rerun on this combined head.
Earlier #87 and original #61 acceptances do not substitute for those checks.
No #64, newer U8 work, storage branch, proof-worker policy or new Core semantics
is included. Root review, bounded fresh acceptance and the authoritative combined
Linux gate remain required; this checkpoint is not published.


## Subsequent preparation with the fixed storage foundation

The earlier 435 preparation and its receipt remain unchanged. The next isolated
merge adds root-owned #88 `b86f2af5f68a8f6d5f8ae1e0fe267327222711fd` before
this unsigned admission, following the ready order #87 → #88 → this frontend.
Three conflicts concerned only the focused model registry, its assertions and
matching CI documentation. Their union retains all thirteen focused models.
No Rust/Core implementation required manual reconciliation or semantic choices.

`LLBC-UNSIGNED-STORAGE-INTEGRATION.json` (removed in the December 2026 proof cleanup as no code read it; see git history) recorded this separate preparation.
All 45 existing proof files and current single/closed completion, product,
reifier/exporter and refusal tools remain byte-identical to 435. The root-owned
Core/backend/storage code, model and private-reference declaration refusals match
#88 exactly; the eight incoming #61 Rust source/test files match d44 exactly.
Removing only the opposite side's added model/test lines restores each parent's
entire build script. Combined light checks passed 85 Node and 52 Python tests.

This supersedes the earlier statement that storage is absent from the prepared
prefix. It does not admit references through the source frontends, public ABI or
Oxc, and adds no #64, newer U8, array or planner work. Fresh current Rust/source/
model/browser acceptance and final combined Linux verification are still pending.
The focused unsigned model run will retain all 45 named ledgers across CoreScalar,
CoreUnsignedValues and LlbcUnsigned; the full gate retains CoreScalarJs and both
storage models separately.


## Fresh combined-prefix acceptance on 9d

Exact source `9d8392bd7bd174c21a77dd9271489ee82a1af1a2`, tree
`f47e2c050a10925b9aeb9199080a1ea70bc5cb26`, passed the bounded current acceptance.
This is a new cohort after #87/#88/#61 reconciliation; it does not replace the
earlier d44 or 435 records. All four crates passed tests and strict all-target
Clippy using jobs=2, incremental=0 and no debug info: tooling 36, Core 42, backend 24,
emitter 75 (177 executions total).

Fresh actual host64 extraction matched 820 native Rust/Core/Oxc observations;
a separate genuine Rust wasm32 extraction/control matched 718. Both profile
declarations passed strict NodeNext TypeScript checking. Fifty-six synthetic
mutations of those fresh extractions (28 per profile) produced the exact intended
normal-exit1 refusal with no signal/resource failure and both outputs absent.
CoreScalar (22), CoreUnsignedValues (12) and LlbcUnsigned (11) completed all 45 named
standard-axiom model ledgers with 4GiB/j1/asyncfalse/warnings. Eight older,
hash-bound fixture profiles emitted byte-identical JS/declarations. One fresh
Chrome 158 correctness profile passed the current host64/wasm32 document; no
browser timings or broader browser gate were run.

The first source controller completed source, strict CLI and model phases, then
correctly stopped at a byte-comparison harness mistake: legacy argument order is
input/output/config, while the adapter replaced its last argument. The incomplete
attempt and actual missing-file error remain intact. A fresh corrected byte-only
attempt changed only output-argument selection/directory and passed all eight
pairs. No compiler/proof changed, no source/kernel reran and no guard weakened.
Mac free memory remained 75% and swap stayed at its 7354.56MiB baseline; Studio's
focused browser window began at 94% free/zero swap with no Lean/Rust process.

`LLBC-UNSIGNED-CURRENT-ACCEPTANCE.json` (removed in the December 2026 proof cleanup as no code read it; see git history) bound exact sources/tools/current binaries,
raw input/stream/model/CLI/browser receipts, the initial failed controller and
its correction. Raw evidence remains at the recorded task-owned external path.
An optional duplicate archive was NOT CREATED: automatic approval review rejected
that additional export because it lacked authorization for the specific private
payload/destination. It was not retried or worked around. This is not a checking
failure; root omitted the optional export so it does not block publication.

Root reviewed this receipt and authorized draft publication. The authoritative
complete Linux gate on the actual combined main tree remains required, held on
#87 followed by #88. Current-source behavioral checks
and small models do not establish decoder/TypeFact/extraction/native-JavaScript/
Oxc/heap preservation. No Aeneas #64 or newer U8/planner/array admission is claimed.
