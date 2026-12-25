# Aeneas fixed-width unsigned stage

This patch implements **u8/u32** values, literals, casts and six comparisons for the
shared Aeneas frontend. It adds no Core/backend type or representation policy and
changes no production default. Existing u32 constructors and JSON encodings are
retained; byte values have a distinct `Value.byte` constructor and `byte_literal`
node. Cast nodes name only u8/u32 targets. Core validation reconstructs operand
widths and rejects mismatches. Calls, immutable records and pure `lift` values
use the existing certified functional path.

The actual extracted Rust fixture produces `UScalar.cast .U32 value` and
`UScalar.cast .U8 value`. Its record construction also produces
`let i ← lift (UScalar.cast .U32 value)`. Reification treats this specific pure
`Aeneas.Std.lift` as return; its definition is `Result.ok`, and the generated
source theorem must prove equivalence. No effectful Result or failure is erased.
Checked arithmetic stays u32-only. Byte arithmetic refuses even in unused or
unreachable functional branches; casts from/to signed, other-width or pointer
scalars refuse.

## Final shared-prefix reconciliation and scoped acceptance

This new isolated checkout merges exact accepted64 `4e0751b` onto final shared
prefix `9d8392bd7bd174c21a77dd9271489ee82a1af1a2`, retaining the published shared
common interfaces, current61, storage-only Core foundation,84 single-root and
closed completion guards,85 timings and87 compiled-exporter/environment reuse.
It imports no U8 matcher daughter, generic matcher-proof template, arrays or
additional source/storage admission. Core/storage semantics remain parent-owned.
The original4e checkout, its complete separate acceptance receipt, and all prior
historical fixtures remain unchanged.

Only build/test and browser-document list conflicts required routine unions.
The new unsigned harness uses the parent's compiled `RunAeneasScalar.lean` and
shared `requireProcessSuccess` for generic successful subprocesses. Proof
positives retain explicit27/14 closed completion inventories and no-sorry checks;
no proof result or mutable reconstruction state is reused. The browser inventory
is now18 (both actual LLBC and Aeneas unsigned documents included), an inventory
count only. The source checkpoint is `5f2bca151ca64ac8b9532dcc579f58b24458acbc`
(tree `e76019d30d97371b222178d8e683b6ac5a4f8d72`); the final documentation
commit changes no compiler, proof-generation or test code.

Fresh scoped acceptance passed 180 Rust test executions and strict all-target
Clippy in four crates; 25 freshly compiled model modules and 182 named standard-
axiom ledgers; the 13-function/707-case unsigned native/Core/Oxc/TypeScript cohort;
product 400/24/49 and selected-decoder48 controls; retained call, alias, predicate,
record48, empty29 and source/refusal/forgery cohorts; current LLBC host64/820 and
genuine Wasm32/718 with56 CLI refusals. Eight prior-input byte profiles were
actually executed.21 source output files and9 applicable counter setup files
matched their separately attributed prior bytes. One fresh-profile Chrome158
unsigned correctness document passed707 cases. No browser timing was measured.

The 152 kernel **commands** comprise123 normal-exit0 positive compilation/check
commands (including setup, models, ledger checks and causal byte controls),22
strict semantic false-claim controls with normal exit1, and7 operational resource/
interruption controls (6 exit1 and1 deliberately quiet exit0). The quiet control
was rejected as proof completion. None of those7 is counted as a semantic
rejection or proof success. All152 had no OS signal.78 untrusted invocations kept
original arguments. All359 retained raw objects were hash-verified;85 output
companion paths are bound. Fresh publication checks passed92 Node and52 Python
tests plus Python/Node/shell syntax checks.

The earlier31-invocation whole-build attempt failed in unchanged
`CounterValidation.lean` at the task4GB cap. It is INVALID resource evidence.
Its available raw streams/inputs survive, but the deleted temporary stage was
not completely archived. CounterValidation and its related legacy normalizer
are **unperformed in this scoped stage**. The unchanged authoritative full Linux
`tools/verify.py` gate must still run every original check with original flags;
no repository check was removed or its budget changed. This scoped receipt is
not a full repository verification or Rust-to-JavaScript preservation proof.

The scoped receipt `AENEAS-UNSIGNED-SCOPED-ACCEPTANCE.json` (removed in the December 2026 proof cleanup as no code read it; see git history) bound the
source, raw evidence, role/status audit and separate historical cohorts. The
original4e and failed first-attempt receipts remain unchanged. Publication is
held on the dependency train landing, actual main merge-tree review and the
new full Linux gate. Aeneas usize remains refused; the U8 matcher daughter and
its proposed proof template are excluded.

## Checked-index AST dependency for the full gate

Draft94 also merges exact PR89 `e213295b4cc7cea30bfaf0fc3144f07225a6dab4`.
Its delta from the earlier published94 head `82442bc` is exactly five reviewed
js-tooling files, two AST documentation/receipt files and two PR93 LLBC
receipt/documentation files. Every incoming file matches that exact prerequisite;
all other tracked source/proof/guard bytes are unchanged. This is not fresh AST
binary validation from the older5f Studio cohort. Fresh92 Node/52 Python and
syntax checks pass. The automatic replacement full Linux gate must check the
combined AST/compiler tree, including all46 AST tests and all original legacy
normalizer/source/browser checks. The superseded gate is cancelled, not passed.
Merge remains held on PR89 landing and actual main/validated merge-tree identity.

## Historical4e isolated port preparation

This port starts at exact published proof-completion head `3c8b68c` plus the
reviewed unsigned backend `ba6bdfa`. It cherry-picks only original PR64 commits
`023f42e` and `547b1b9` (original parent `74eb8ab`). Original PR61 and old
product/exporter-reuse ancestry are not imported. The Core U8/U32/Usize contracts
and backend representations remain unchanged. This Aeneas stage admits only
fixed U8/U32; usize remains refused because original Rust target provenance is
unavailable. The retained Bits64 Core profile is irrelevant to admitted widths.

The generic declaration/checker dependency is the separately owned shared
precursor `56aa07cadede85ca35370d45f31a754918d10a16`, based on exact unsigned
backend `8bae319`. Its three-file source/test scope passed 67 emitter tests and
strict all-target Clippy independently. It preserves the legacy U32 parser's
errors while new U8/Usize lanes parse full u64 before Core bounds checks. It is
integrated here as a shared dependency, not silently attributed to this frontend.
The earlier temporary patch identity remains in the preparation receipts.

That preparation preserved products, registered nominal alias checks,
focused return/fallback and profiling. The direct current
`ExportAeneasScalar.lean` entry replaces the unavailable old compiled-run wrapper.
Whole certificates require all 13 callee +13 source +JSON ledgers (27); the
coherent byte-only control retains 13 callee +JSON (14) before a strict restored
source-failure check. Admission checks use exact normal-exit1 diagnostics,
fatal/process exclusions and paired absence before and after each fresh case.
Each run has an immutable unique evidence directory. Browser inputs are selected
from a completed native run report; certificate-only runs cannot publish them.

That isolated port had **17** prepared browser documents (including synthetic
Core unsigned and Aeneas source unsigned); the independent LLBC source port adds
its own document later. This is inventory only, not a browser/full-gate pass.
Focused current capture on prepared `99b58e7` compiled five current models at
4GB/j1/async=false/warnings and audited all 53 public theorem ledgers with
standard axioms only. The retained actual f1b loop source was hash-bound and
recompiled; no fresh extraction is claimed. Each changed loop-result mutation
has its own fresh complete four-ledger positive and actual normal-exit1 negative
capture. The current fixture is separate from the unchanged historical receipt.
This is not full source64/native/browser/full-gate acceptance. The shared precursor was integrated at that preparation point; later complete4e
acceptance is a separate recorded cohort, preceding this final-prefix merge. The controls
below are historical cohorts with their original source identities and counts.
The new guard-process/text tests are synthetic controls, not Lean proof evidence.

## Why usize remains refused

Pinned Aeneas `Aeneas/Std/Scalar/Core.lean` defines unsigned pointer width using
`System.Platform.numBits` (including `UScalarTy.Usize.numBits`). The Lean host
therefore cannot establish the target width of arbitrary Rust input, especially
when extracting Wasm32 on a 64-bit host. This patch does not invent that bridge.
The existing Aeneas Core-unit profile remains Bits64, but selected operations
here have fixed widths, so neither u8 nor u32 depends on that profile. A future
usize stage needs explicit original target provenance and a justified connection
to its functional scalar representation.

## Historical original PR64 bounded checks

These results precede final dependency integration and the full merge gate:

- Three synthetic Rust interchange test groups passed on the Studio. They cover
  every byte literal, four fixed cast pairs against Rust casts, all six typed
  comparisons, invalid/mixed lanes and unsupported dead arithmetic. These are
  handbuilt functional JSON tests, not source certificates.
- Ten fresh Lean modules compiled with the pinned Lean 4.36.0 toolchain, including
  the model, compositional encoding, call/loop bridges, tactics and exporter.
  All ten new `AeneasUnsigned.lean` laws kernel-checked. Their axiom ledger uses
  standard propext/Classical.choice/Quot.sound where required; no custom axiom,
  sorry or native oracle was accepted.
- A fresh actual Rust/Charon/Aeneas host extraction produced 13 selected source
  bodies including a private callee. Every generated source-equivalence theorem
  and exact document-byte certificate checked. A mismatched literal byte input
  was rejected. A coherent u8-to-u32 cast forgery first passed its byte-only
  positive control, then failed the restored source proof. Three unsupported
  exports (byte addition, usize and signed cast) refused without output.
- That successful source cohort is **certificate-only: zero native/Core/Oxc
  comparisons and no browser/full-gate claim**. Its artifacts and report were
  retained under the Studio worktree's `target/browser-fixtures/aeneas-unsigned`,
  and copied locally to `/private/tmp/aeneas-unsigned-studio-evidence`.

The source certificate run used the existing untrusted exporter settings
(`-DwarningAsError=true --run RunAeneasScalar.lean`). Every certificate/model
kernel check retained `-j1 -M4096 -DElab.async=false -DwarningAsError=true`.
An initial attempt incorrectly imposed the kernel memory bound on the exporter
and failed resource checking; it counts as no evidence. A subsequent attempt
failed only a refusal diagnostic matcher, which was corrected before the complete
successful cohort. The untrusted exporter cohort's diagnostic maximum RSS was
about 5.51 GiB; Studio memory pressure stayed low and swap was zero. These are
resource diagnostics, not 1/2/4-worker benchmark measurements.

## Historical subsequent focused native/Core/Oxc cohort

With exactly two explicitly temporary files copied from the frozen LLBC unsigned
track (generic declarations and scalar diagnostic checker), the default source
harness subsequently passed **707 actual host Rust/Core/Oxc comparisons**,
TypeScript checks, primitive noncoercion, negative-zero and snapshot boundaries.
That fresh cohort reran all 13 source theorems, exact bytes, both negative controls
and three admission refusals, including the final process/resource guards. It is
separate from the earlier certificate-only cohort. A separate focused Chromium 158 run then passed all 707 observations and
the shared boundary checks against those same generated artifacts. No full-gate
result is claimed. Artifacts and a full-file hash manifest are retained locally in
`/private/tmp/aeneas-unsigned-studio-complete-evidence`; the earlier certificate-only
archive remains unchanged.

This Studio job overlapped an unmeasured proof-tooling warmup. Its elapsed/resource
diagnostics are not proof-worker performance evidence. Compiler/model settings
were unchanged; no shared Lean dependency was rebuilt or modified.

## Historical original integration and dependency

The patch is now rebased at `023f42ef0c6f69a8403348c56c32216a5693395b`
on the published LLBC unsigned parent `74eb8ab`. The generic declaration printer
and scalar diagnostic checker are supplied by that parent. The earlier Studio
cohort used exactly those two files as temporary copied dependencies; root checked
their bytes against the parent and removed the temporary copies before rebasing.
The historical dependency hash record remains at
`/private/tmp/aeneas-unsigned-temporary-dependencies.json`.

The ordinary build now separately kernel-checks `AeneasUnsigned.lean` after
`AeneasEncoding.lean` and runs the complete `aeneas_unsigned.mjs` driver after
the existing Aeneas record driver inside the same Lake environment. The authoritative
browser list retains its prior seventeen documents and adds the actual-source
`AENEAS UNSIGNED PASS` document, for eighteen total. `--certificates-only`
remains a diagnostic mode and is never used by the full gate.

On this integrated revision, fresh local source/model/TypeScript/Chromium checks
passed, followed by the **complete authoritative verification suite with all
eighteen Chromium documents** and full repository lint, run serially. This retains
the existing four Rust crate suites, all source/byte/negative/mutation/forgery
checks, actual loop/native/legacy controls, genuine LLBC host64/Wasm32 checks,
declarations, DOM and Todo checks; the new 707-observation source cohort also runs
inside the ordinary build. No check was skipped in the successful full rerun.

The first integrated attempt exposed a missing exhaustive `Value.byte` alternative
in the existing handwritten u32 loop-result codec proof. One explicit rejecting
case was added; `decodeU32` and its contract are unchanged. A separate bounded
kernel check passed, then the complete suite was rerun from the beginning. The
failed compile and its recovery output count as no accepted proof evidence.

All **22** rebuilt default distribution files match the previously verified byte
map exactly. All **five** generated proof files match verified LLBC parent
`74eb8ab`, with the exact file set unchanged and no extra proof outputs. The
semantic integration inputs are `tools/build.sh`, `tools/verify.py` and that one
codec-proof case. Local evidence is retained in
`/private/tmp/aeneas-unsigned-integrated-full-retry.log`,
`/private/tmp/aeneas-unsigned-integrated-lint.log` and
`/private/tmp/aeneas-unsigned-integrated-audit.json`; the failed first full attempt
remains separately in `/private/tmp/aeneas-unsigned-integrated-full.log`.

These are correctness checks, not performance measurements. Earlier separate
Studio cohorts remain recorded above; their timings are not pooled with this run
or any proof-worker benchmark. Hosted exact-head verification and publication
remain root integration steps.

## Proof limits

The new laws concern functional byte construction, codec injectivity/disjointness,
cast evaluation, mathematical widening, equality and arithmetic refusal. Generated
certificates check each actual extracted declaration and exact interchange bytes.
They do not establish Rust-to-Aeneas extraction, original target metadata, Rust
JSON/Core TypeFact preservation, operand/SSA correspondence, JavaScript Number
or signed-zero semantics, Oxc printing/parsing/minification, alias heaps or complete
Rust-to-JavaScript verification. Tests and these model lemmas are separate evidence.
