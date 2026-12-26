# Opt-in LLBC scanner certificate

The checked candidate is the standalone module from `scalar-unit-emit llbc`
with [scanner-scalar-unit.json](../scanner-scalar-unit.json). The unoptimised
audit output is 17,580 bytes, SHA-256
`54528cbcf1e94df40aa825f41005d5ded3db3cddca57c801de7df15275c74f66`.
The checker uses the entire input. The hash is for identifying the run.
This candidate still exceeds the 2,048 raw byte limit.

## First failure on the audit module

The same LLBC produced the Aeneas `MarkdownModel.scan` used by the
[original proof](translation-validation.md#scanner-javascript-translation-validation).
The original `ValidateScannerMain.lean` (since replaced by the JsCore executor) accepted the shipped scanner and
rejects the standalone unit before writing a certificate. The very first
line differs from `ScannerJs.preamble`. The new module has local helpers
and a dispatch loop with incoming arrays instead of the imported add helper
and labelled loop with a switch.

On the same input, `JsCore.Parse.tokenize` fails at the first `0n` in the
index check. Removing both BigInt suffixes in a diagnostic copy permits
lexing but `Number(index)` still fails parsing. Replacing that conversion
with the index in the diagnostic copy permits `parseProgram`. None of the
modified texts enter the proof. JsCore has concrete loop semantics, but its
scalar symbolic executor lacks loop execution and a symbolic byte view.
This checker leaves JsCore and both existing scanner validators alone.

## What is checked

* [JsDispatch](../proof/JsDispatch.lean) interprets the restricted loop syntax
  using JsLoops values, checked addition and faults. It evaluates declarations
  in order. All operands of an edge are read from the old frame before the
  new incoming array and state replace it. Only private fresh arrays are
  represented as lists. No array escapes, mutates or undergoes an identity
  test. Copies of a view denote the same stable sequence.
* [SharedScanner](../proof/SharedScanner.lean) supplies the 21 blocks, including
  unused operands. The successful length test justifies the static index
  cap, load and offset addition. Every path back to the header consumes
  at most ten dispatches. Induction on the remaining bytes proves
  `expected_scan` with any fuel at least `10 * length + 6`. Heading overflow
  exits immediately. This theorem alone concerns the reference program.
* [JsDispatchText](../proof/JsDispatchText.lean) defines its canonical concrete
  syntax. The wrapper, helper definitions, index check (including the
  unreachable BigInt arm), binders, tests, edge writes, continues and export
  all participate. [SharedScannerBytes](../proof/SharedScannerBytes.lean)
  checks the entire rendering against `include_str` by kernel reduction.
  Recognition accepts only this spelling. The binary preflight also compares
  the actual bytes before UTF-8 decoding. Neither a digest nor an externally
  supplied parse tree can establish the theorem.
* [SharedScannerArtifact](../proof/SharedScannerArtifact.lean) composes the
  exact-text execution theorem with the independent Aeneas model, phase
  bound, arbitrary chunking and marker count. Invalid modeled arguments
  throw. The printed axiom sets use only Lean's standard logical axioms.

This is an exact-output certificate **under the restricted dispatch
semantics**. The fixed wrapper and helper syntax has the contracts in
`entry`, `Op.eval` and `JsLoops.primitive`. The correspondence between this
syntax and an ECMAScript engine remains an assumption. There is no theorem
about general JsCore execution, the emitter, Charon extraction or the
correctness of Aeneas. Inputs to the model are genuine stable byte views of
length at most `u32::MAX` and natural-number scalars. The proof abstracts
exception values to `.thrown`. Getter effects, coercion, negative zero,
exception identity and mutable aliases require runtime tests.

## Focused run and integration

Use the pinned Lean 4.36 Aeneas environment after the original proof stage.
Put that stage first on `LEAN_PATH`, including its fresh `Scanner`,
`ScannerBounds`, `JsLoops`, `ScannerJs`, `ScannerSpec` and `ScannerValidation`
objects. Use an unused output directory. Given absolute `repo` and `stage`
paths, the focused inputs can be produced with the existing binaries.

```sh
"$repo/target/emitter/debug/scalar-unit-emit" llbc "$stage/scanner.llbc" \
  "$repo/scanner-scalar-unit.json" "$stage/scanner-unit-llbc.mjs"
rustc --edition=2024 -C overflow-checks=on "$repo/tools/scanner_native.rs" \
  -o "$stage/scanner-native"
node "$repo/tools/test_shared_scanner.mjs" "$stage/scanner-native" \
  "$stage/scanner-unit-llbc.mjs" "$stage/dist/scanner.mjs" "$stage/shared-scanner-proof"
```

For integration, pass the same unit bytes and native runner as the LLBC
scanner history stage. Bind them to the same extraction as `Scanner.lean`.
The checker uses one Lean worker and gives the full literal equality a
larger thread stack. It stages a byte-identical copy before execution.
Every textual mutation must fail the preflight and a fresh equality claim
against the already checked literal. These are stale-byte controls.
An invalid UTF-8 suffix is checked separately. Resource failures, timeouts,
signals and unrelated diagnostics fail the run. The runtime checks cover
native histories, ordinary input guards, changing length getters, fresh
returns and exception order. Retain the original proof and mutation suite,
Core comparisons, strict TypeScript, browser, refusal and size gates.
No default or CI entry point changes here.

## Compact candidate review

| Change | Required check |
| --- | --- |
| Spelling, helper removal or renaming | Rebind all bytes and review the concrete syntax and helper contracts. |
| Reordered or trimmed block operands | Recheck every incoming slot, view and index copy, return projection and edge against the new graph. |
| In-place transfers or flattened locals | Prove simultaneous reads survive overwrites and aliases. The fresh-array assumption no longer suffices. |
| Recovered loop, switch or branch | Model the actual tests, joins, break, continue and fall-through order. Reprove progress, fuel and overflow exits. |
| Bounds or arithmetic simplification | Prove the cap and exact arithmetic from the corresponding successful guard. Preserve the number and order of length observations and the first thrown error. |

Recheck the actual compact module with fresh mutation sites and the same
native and browser histories. The declarative marker and Aeneas source
theorems can be reused if the Rust model is unchanged.
