# Registered alias ordering controls

These are handwritten Lean definitions paired with synthetic metadata mutations,
not extracted Rust and not native conformance observations. The synthetic source
claims four local nongeneric empty structs. The Lean pair deliberately aliases
three registered identities to U32, Bool and Prod, while GoodUnit is a valid
registered Unit alias. OrdinaryProduct is deliberately unregistered.

The bad-product root has primitive public parameters/results and a private
product-valued dependency, so public-product signature refusal cannot substitute
for checking the registered nominal invariant. The ordinary private product is a
positive control for continued internal structural-product support.

## Bounded acceptance recipe

Compile ProductAliasGuard.lean freshly with the pinned Lean/Aeneas dependencies
and retain its source/module hashes. With the staged exporter and fresh outputs,
run each cases.json root using --closed-calls --nominal-types translation.json
source.llbc.json, following the exporter's actual CLI argument order. The two
positives must retain every source/codec/byte claim, kernel-check at unchanged
budgets, and print the final JSON completion ledger without sorryAx. Do not use
these fixtures to claim new Rust extraction or public product admission.

For every negative, require both output paths absent before spawning and after
normal exit1. Capture the actual complete diagnostic first. No new diagnostic
matcher/catalogue entry is pinned until that trace is reviewed; process/resource
failure is never refusal evidence. Save raw source, JSON, stdout/stderr, statuses
and exact hashes. No commands in this recipe have run during preparation.

## Recorded bounded execution

Private checkpoint 9332d91723b85e1a8fd4bc6462dd3a25b42ff8b0 freshly compiled this
module. GoodUnit and the ordinary unregistered product completed all source,
callee and JSON claims under the unchanged 4GiB kernel budget. All three bad
registered aliases returned normal exit1, empty stdout, no output pair, and:

```
uncaught exception: nominal metadata does not describe a monomorphic Unit alias
```

Only after those actual traces was the exact `nominal-unit-alias` reason added
to the strict catalogue, with resource/signal/non-1/extra-exception controls.
Raw inputs and traces are retained in the external validation-01 alias-controls
archive; emitter/PRODUCTS-INTEGRATION.md binds the final receipt. `cases.json`
is the preserved initial unexecuted plan, not a fresh observation receipt.
These observations remain handwritten Lean/synthetic metadata evidence.

The durable CI driver is `tools/product_alias_checks.mjs`, called by the loop
export harness. It retains raw module/kernel/refusal outputs and checks complete
explicit dependency/claim inventories. A later fixture-only `fixture_ready`
ledger checks module completion; it was not present in the frozen validation-01
fixture. That ledger and durable wiring passed a separate fresh eight-invocation
run at private1a1590c9 (its receipt, emitter/PRODUCTS-VALIDATION.json, was removed in the December 2026 proof cleanup; see git history). The final combined
full CI remains pending; the original two positives/three refusals retain their
separate frozen evidence.
