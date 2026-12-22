# Proof construction and completion checks

Pure functional-IR return certificates first try a small semantic simplifier. An
unclosed goal or ordinary tactic error restores the saved tactic state before
running the existing fallback. Runtime, interruption and internal exceptions
propagate. Lean checks every constructed proof term. This changes certificate
construction and completion diagnostics; compiler admission and runtime code are
unchanged.

Positive checks require normal exit0, captured clean streams, no `sorryAx`, each
expected source/callee theorem declaration with its immediately following axiom
ledger, and exactly one final JSON ledger on stdout. The expected function count
comes from the JSON document or an explicit pinned count (1–256). The checker
refuses missing, duplicate or extra claims/ledgers and moved print directives.

The supported inventories are explicit:

- Whole unit: every callee and source claim plus final JSON (24 functions →49).
- Byte-only control: every callee plus JSON (24→25), after intentional source-claim removal.
- Selected decoder control: every callee and every source except one validated
  index plus JSON (24→48). Its two codec laws alone are removed with that source
  claim; restoring the obligations must fail. Sibling obligations remain.

These counts are required top-level ledgers, not total theorem counts. Auxiliary
step, codec and representation obligations remain in the complete certificate.

Fresh bounded acceptance used `f1b68d8` (tree `d898287`): 20 models; 400 total
loop/product rows (240 existing +160 aggregate); separate 48-record, 29-empty/Unit
and eight-predicate cohorts; two handwritten alias positives and three exact
refusals. Seven retained actual-source call bodies were freshly compiled,
exported and kernel checked. All source/byte forgery and refusal controls passed.
Seven durable proof-construction/resource units and Unicode/NUL/concatenation
controls passed. All 21 compared JSON/JavaScript/declaration files stayed exact.

Intentionally failed resource units are resource-propagation observations. They
are neither accepted proofs nor semantic false-claim evidence. The separately
proved true depth-limited claim is rejected by both generic positive and
false-claim classifiers. Its pinned diagnostics do not establish which catch
path produced them.

The diagnostic-only integration `e4132a5` preserves every accepted proof/source/
guard hash. Removing timing indirection restores the accepted build and Python
subprocess commands byte-for-byte. It adds 35 original timing wrappers plus the
return-unit command, with unchanged arguments and failure behavior. Combined
light checks passed: 65 Node tests and 42 Python tests.

The compact receipt `PROOF-COMPLETION-VALIDATION.json` (removed in the December 2026 proof cleanup as no code read it; see git history) retained exact source,
certificate, guard and generated-output hashes. Raw command/source receipts are
archived separately. The complete Linux gate remains authoritative. These checks
do not close Rust/Charon extraction, actual frontend/TypeFact/heap preservation,
source printing, or native JavaScript/Oxc/minifier bridges. No runtime performance
or complete-verification claim is made.
