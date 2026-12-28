# Compact scanner replay

The [browser package](scanner.md#emitted-output) installs the shared LLBC
scanner compiled with `backend-js/compact-control`. Full verification checks
its exact JavaScript bytes and those of a second compact module emitted
from Aeneas. Each module has its own layout and Lean rendering.

| Input | Raw bytes | Bytes charged | SHA-256 of module |
| --- | ---: | ---: | --- |
| LLBC | 1,503 | 1,685 | `cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5` |
| Aeneas | 1,718 | 1,900 | `76557141fccc32a938677bb50c83cd75707bfd522942f691908f95f9fdd27032` |

Both modules include checked addition. The replay charges the 182 bytes
of `dist/scalar-add.mjs` against each 2,048-byte limit even though neither
module imports it. The digests identify the reviewed modules. Lean checks
their entire text.

## Combined gate

[Full verification](../tools/verify.py) runs the following checks after the
[build](../tools/build.sh) installs the shared scanner.

1. The default shared CLI built with the compact profile and
   [scanner-bindings.json](../scanner-bindings.json) must reproduce the installed
   `dist/scanner.mjs` and `dist/scanner.d.mts`. The focused `scanner` suite
   includes this comparison and the native tests.
2. The [compact verification driver](../tools/verify_compact_scanner.py) emits
   fresh LLBC and Aeneas candidates with `scalar-unit-emit`. It compares the
   LLBC pair with the installed files before starting the
   [proof replay](../tools/test_compact_scanner.mjs).
3. The replay checks exact text and model agreement for both routes. It
   independently extracts the Rust scanner and requires both re-emitted
   JavaScript and declaration pairs to match their candidates. It challenges
   the LLBC layout with 22 edits and the Aeneas layout with 24.
4. The driver checks the revisions, digests, sizes and parity reports, then
   serves each accepted module to the [Chromium test](../browser/scanner-unit-llbc-test.html).
   The page verifies file digests before importing the module. Each route
   covers 4,247 native histories and eight changing-length controls.
5. The [package comparison](../tools/cli_equivalence/verify.sh) compares the
   packaged scanner and staged site files with the checked LLBC pair.
   Its [Lean replay](../tools/cli_equivalence/proof.mjs) repeats the loop and
   byte checks on the packaged module.

The full workflow retains the compact replay and browser reports under
`target/retirement-*/compact/replay/`. Running the build or the focused
`scanner` suite alone omits the compact LLBC proof replay. The build also
checks the [ordinary shared dispatch scanner](shared-scanner-proof.md)
and the compact Aeneas output. The generated
[JsCore certificate](translation-validation.md#scanner-javascript-translation-validation)
in `proof/generated/ScannerArtifact.lean` reads `dist/scanner.mjs`.

## Replay

For the complete check, including installation and browser comparisons,
run `python3 tools/verify.py --aeneas-dir "$bundle" --chrome "$chrome"`.

To repeat only the proof and native parity checks, set `$candidates` to
the directory containing both module pairs, such as
`target/retirement-<run>/compact` from a full run. Use the pinned Rust and
Lean toolchains, installed npm dependencies and a prepared Aeneas bundle
with Charon, its driver and the compiled Lean backend. The replay rebuilds
the scanner and exporter proof objects in a fresh directory.

```sh
work=$(mktemp -d)
compiler_revision=$(git rev-parse HEAD)
cargo build --locked --jobs 1 --manifest-path emitter/Cargo.toml \
  --features backend-js/compact-control --bin scalar-unit-emit --bin scalar-unit-check \
  --target-dir "$work/compiler"

node tools/test_compact_scanner.mjs \
  --compiler-revision "$compiler_revision" \
  --emitter "$work/compiler/debug/scalar-unit-emit" \
  --checker "$work/compiler/debug/scalar-unit-check" \
  --bundle "$bundle" --dist "$PWD/target/legacy-reference/dist" \
  --tsc "$PWD/node_modules/typescript/bin/tsc" \
  --candidates "$candidates" --out "$work/replay"
```

`$candidates` contains `scanner-llbc.mjs`, `scanner-llbc.d.mts`,
`scanner-aeneas.mjs` and `scanner-aeneas.d.mts`. The reference directory
contains `scanner.mjs`, `scalar.mjs` and `scalar-add.mjs`. The runner does not write
to either input directory. It mirrors the existing scanner parity harness
in scratch space so its relative emitter binding resolves to the supplied
binary. Legacy code is used only as a comparison implementation.

Require exit zero and `complete: true` in `$work/replay/report.json`. The report
records the proof HEAD, tool versions, input and binary digests, commands,
stdout and stderr digests, generated artifact identities, mutations and both
parity receipts. The compiler revision is supplied by the caller. Its build
provenance and the pinned external toolchain still need independent control.
The runner extracts once from unchanged `src/scanner.rs` with overflow checks,
generates `MarkdownModel.scan` and checks the source and JSON certificates
for `scan` and `scan_loop` on a 64-bit target. Both emission paths must
reproduce the corresponding input JS and declarations byte for byte.

## Proof boundary

* `JsCarriedLoop` evaluates a restricted loop language with fresh temporaries,
  ordered slot writes, checked addition, an index guard, bounded loads,
  branches, explicit back edges and pair returns. `CompactScanner` supplies
  the two programs. LLBC saves single-use predicates. Aeneas invokes a private
  loop with offset zero and projects both fields before repacking.
* [CompactScannerText](../proof/CompactScannerText.lean) renders that syntax
  with fixed helper, binding and public wrapper layouts. In
  [CompactScannerBytes.lean](../proof/CompactScannerBytes.lean),
  `CompactScannerArtifact.bytes_match` uses kernel reduction against both
  `include_str` inputs. A separate byte comparison rejects invalid UTF-8.
  `execute` accepts only the matching rendering for the selected route.
* [CompactScannerLoop](../proof/CompactScannerLoop.lean) proves exit before
  index use and one step per byte. The loop has fuel for the final failed
  condition. The [model theorem](../proof/CompactScannerArtifact.lean)
  `scan_implements_model` relates the public result to the generated Aeneas
  model on every stable slice of length at most `u32::MAX` and every incoming
  `u32` pair.
  `scan_overflow_iff` includes markers crossing chunk boundaries.
  `scan_bounded_exact` preserves phase at most two from a valid phase when
  the actual marker count fits. The streaming theorem allows arbitrary
  chunking with each chunk within the size bound.
* The fixed templates assume ordinary JS built-ins, exact natural-number
  operations in range, fresh private pairs and result objects, correct
  lexical bindings and stable byte views. The proof distinguishes thrown,
  stuck and exhausted execution. It abstracts away JS exception identity,
  signed zero, hostile getters and mutation during reads. Runtime controls
  exercise these cases alongside native histories, Core transitions and
  strict TypeScript. This is a certificate for two restricted programs.
  General ECMAScript semantics, extraction fidelity, compiler preservation
  and browser behaviour remain outside this theorem.

Each valid text has a positive equality control. Every edited text must fail
both preflight and a fresh Lean equality against the previously checked
literal. A coherent byte-test change from 35 to 36 also passes its own
rendering equality, then fails the original scanner result on bytes `[35, 32]` for
both layouts. Resource failures, missing claims or unrelated diagnostics
fail the run. New layouts, slot mappings, helpers, projections, guard motions
or loop transfers need renewed recognition and semantic review. A change
to the JS observation model needs additional semantics and tests.
