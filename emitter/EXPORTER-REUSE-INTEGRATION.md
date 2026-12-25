# Current compiled exporter reuse integration

Base: published product integration #80, commit
`90660e312d84a71537f21efb607bcf7b4b2d5f8a`. This ports only unique #55 commit
`a5680a26813ea3585d47927a60734980c14076f4`; it does not merge its old #52/#54
ancestors or create another reuse implementation. Inherited #77/#79 tooling,
AST/profile contracts and #80 product/nominal contracts remain intact.

Each fresh build compiles ExportAeneasScalar once, then calls RunAeneasScalar.
A bounded same-module batch imports only an immutable source Environment once.
Every request still enters exportOne/exportClosed with fresh Reader, State,
Meta/Core context and nominal/layout state. Source files, theorem generation,
proof budgets and every separate kernel/source/exact-byte/forgery/refusal check
remain. The direct source path is retained for source/compiled-single/batch byte
comparison. No proof result or compiled exporter is restored across builds.

The original3 signature and26 sequencing requests keep their separate output
pairs and individual kernel checks. The new reuse control requires all three
report entries (valid, refused, valid), normal OS exit0 with empty streams,
explicit logical request codes, exact refusal identity and paired output
absence. Logical request exit_code1 is never converted into an OS exit1.
Malformed, empty, oversized and cross-module batches have exact observed
process diagnostics and fresh paired sentinels. I/O failures are not
transactional; failed entries are never consumed as successful outputs.

The early registered-nominal invariant precedes primitive/Prod normalization.
The product400 cohort, explicit49/48 completion inventories, codec/step laws,
public-product refusal, nominal-alias controls, typed source contracts and all
strict Python refusal helpers remain. All callers, including the new alias CI
driver, use the compiled wrapper. Existing #77 timing/cache code is preserved.

## Historical and current evidence

`tools/fixtures/pr55-reuse-refusals.json` is byte-unchanged historical850/55
process/report evidence. Its legacy currentExporterHash/fresh55 labels still
refer to those historical sources. Frozen text under pr55-history is bound to
actual git-show a568 source and the exact prepared guard patch
`c23e301a7428aca14e16b58367935c32f01eadd61db4dd43755e1daf13b8900e`.
The historical guard snapshot is not the newly adapted guard. No historical
hash has been relabelled as current. Fresh current source/module/driver/model
bindings and actual process evidence must be recorded separately after a lease.

Lightweight validation:67 Node tests and12 validation-tooling tests passed;
JavaScript/Python/shell syntax passed. A source reversal audit restores the
exporter byte-exactly to #80 after removing only #55 Environment plumbing,
showing generated proof strings and reifier/type behavior are unchanged. Python
AST checks preserve all four strict helper bodies, all10 negative callsites and
all8 syntactic individual kernel-call expressions (loops still check every
request;8 is not the number of runtime proofs).

## Fresh bounded current acceptance

Executed source `27a128e37ad5127d712af0c820504b8f9396c2ca` (tree
`ba924ff6912e1878f476402f4b125abba62824a3`) passed fresh local acceptance:
20 dependency models, one staged exporter compilation, fresh Rust/Charon/Aeneas
fixtures, every separate source/byte kernel, 400 product rows/24 definitions with
49/48 required top-level ledgers, signature3/sequencing26, seven closed bodies
with95 native observations, record48, empty29, predicate8 and alias5 controls.
These are distinct cohorts; do not pool their counts or reuse historical55 data.

Source/compiled-single/batch exact bytes passed for scalar, product, non-product
closed and nominal-metadata contexts. Six accepted batch reports contain41
logical requests. Registered-good/registered-bad/unregistered-good verifies
Reader/layout reset; Unit/missing-owner/u32 verifies closed recovery. Every
kernel used4GiB/j1/asyncfalse/warnings; exporter execution budgets were unchanged.
No browser/full gate, new benchmark, default switch or general preservation
claim follows from this run.

The archive retains196 Lean invocations:192 accepted checks and four invocations
from three invalid temporary harness probes. Those probes incorrectly expected
records:[] instead of an omitted key, copied an .olean without its required
.server companion, and expected the scalar diagnostic instead of the stronger
closed-owner preflight message. Strict guards stopped them; their raw artifacts
remain, and fresh corrected probes passed. No compiler/proof source or budget
changed. These are not semantic rejections or observed compiler regressions.

The compact `EXPORTER-REUSE-ACCEPTANCE.json` (removed in the December 2026 proof cleanup as no code read it; see git history) bound current source/model/driver/
binary hashes and a fully content-verified1704-file archive separately from the
unchanged historical fixture. The main capture saved transient source/main
.olean files but not every .server/.private companion; persistent stage outputs
retain companions and later closed recovery captures/rebuilds them. We do not
claim complete transient import-closure archival.

Current single-root files completed normal0 and printed source_eq after
json_matches, but35 named json_matches ledgers are not emitted. No quiet
interruption was observed. Closed-only#82/f1b does not fix this; Root's separate
single-root two-claim helper/print follow-up is pending. This port reuses the
existing guard and changes no proof strings or completion API independently.

Publication/integration remains held for those shared completion changes and
root review, then the unchanged complete gate on the final combined head.
This setup change does not establish general extraction, TypeFact/heap,
native-JavaScript/Oxc or minifier preservation.

## Prepared reconciliation after85 and86

The27a acceptance and all original receipts above remain historical records;
they are not acceptance of this newly integrated scope. Private intermediate
`77e81c06a256da180dd6e9e79cbbc5bd6805390b` merged exact85
`5f6058f9b785edd78bc09ad66997ca616db77be1`. Five routine conflict files
(CI documentation, exporter plumbing, loop driver, build wiring and Python unit
driver) were resolved toward85's focused proof construction, immediate single
source/JSON prints, complete closed inventories and strict negative timings.

Reuse positives now call the shared requireSingleCompletion or
requireClosedCompletion directly; closed count comes explicitly from the saved
JSON functions array. No parallel completion API or fallback marker remains.
Every individual per-request kernel and strict OS/logical-report distinction,
public-product/nominal recovery and malformed-batch/output check is retained.

Exact86 `b3878cee15eb450091d0ad67191b8e6e850ff3da` then merged cleanly as
`f8cff8f2f45f65864f8992c943ecc6b276684d23`. Its only delta from85 is the
approved three emitter common-prefix files; all55 protected model/reifier/
completion/control/history inputs were unchanged by that merge. No other
branch was merged. Original27a/738 checkpoints also have local archive refs.

Preparation audits restore the exporter byte-exactly to86 after removing only
55 Environment plumbing, including every generated focused proof string and
both immediate single-root markers. Four strict Python helper ASTs, ten negative
callsites, four direct Lean kernel expressions and all five shared completion
CLI call expressions remain.79 Node and50 Python light tests plus syntax/diff
checks pass. These are preparation results only: no new Lean/Cargo/Studio,
source extraction, isolated-kernel acceptance, benchmark or full CI was run.
Root must review/pin this final scope before fresh bounded acceptance and
publication/full CI. The old35-unprinted-ledger limitation describes27a only;
this new wiring requires both named single-root claims through the shared API.


## Fresh combined-prefix acceptance at b158

The reviewed source `b1581ed9882deedc20f9035e7b6acd0f0f124d11`, tree
`8440aac7c3d9846ac7a24a3250a3e8398a442b80`, passed fresh Studio acceptance.
This supersedes the preparation-only status above; the older 27a receipt and
its unprinted-single-ledger/import-companion limitations remain historical.
`EXPORTER-REUSE-CURRENT-ACCEPTANCE.json` (removed in the December 2026 proof cleanup as no code read it; see git history) bound this separate cohort and archive.

Fresh current compiler binaries, all 21 models (including CoreScalarJs and
CoreUnsignedValues), and one staged exporter compilation passed. Every genuine
single-root certificate used the shared two-claim guard: all 35 printed both
source_eq and json_matches. The product cohort retained 400 total cases across
24 definitions, its 49 top-level claim ledgers, and the selective wrong-decoder
control's 48 retained ledgers. Separate signatures (3), sequencing (26), closed
calls (7 definitions/95 native observations), records (48), empty/Unit (29),
predicates (8), and five handwritten alias controls passed their current source,
byte, native/Core/Oxc/legacy, TypeScript and boundary checks as applicable.
These cohort counts describe distinct existing fixtures, not pooled timings.

Source, compiled-single and same-module batch JSON/certificate bytes matched.
Fourteen batch processes included six complete normal OS0 reports with 41
logical requests. Nominal Reader/layout reset and closed Unit/missing/u32
recovery preserved the distinction between logical request code1 and process
exit1. Malformed manifests/reports, output absence and exact refusal controls
remained strict. The generated 32/64 unsigned ABI controls are handbuilt Core
checks, not extracted unsigned Rust frontend admission.

The 207 actual Lean invocations include 96 successful kernel/module commands,
20 strict false-claim kernel refusals, 35 successful untrusted setup/export
commands and 49 untrusted admission/protocol refusals. Five intentional resource
propagation units and two interruption observations are separate operational
controls: they are neither proof successes nor semantic false-claim negatives.
Every kernel retained 4GiB/j1/asyncfalse/warnings; untrusted execution budgets
were unchanged. No acceptance proof was changed or rerun to repair a failure, and no guard was weakened. A read-only finalizer
assertion initially included exit1 controls' printed placeholder ledgers in its
positive inventory; that attempt is retained, and the corrected summary filters
actual successful process status.

The archive preserves raw streams, per-invocation inputs, all owned imported
module companions, generated artifacts and current CLI binaries. It hash-binds
18,561 immutable prepared import/companion files separately. All recorded
source/capture hashes passed audit. Studio remained at 94% free memory and zero
swap. Durations/RSS are diagnostics, not a new benchmark or full-gate speed claim.

Root reviewed this acceptance and authorized draft publication. The authoritative
complete Linux gate and actual combined main-tree equality are still required,
held on 86 and its prerequisites. No browser timing, default-policy switch, 61/64 frontend
ancestry, or completed Rust-to-JavaScript/TypeFact/native-JS preservation claim
follows from this acceptance.

A physical external backup under
`/Volumes/RemoteWork/codex-rust-js-builds/2026-12-09/exporter-reuse-55/current-b158-acceptance-02`
passed independent SHA, all 1,638 regular-file contents, embedded manifest and
symlink checks. Both Studio originals and its persistent archive remain.
