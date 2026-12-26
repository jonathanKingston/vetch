# Compact scanner replay

This additional opt-in check covers the `backend-js/compact-control` scanner
at compiler candidate `6f04d79d0e83c8aa4c636eb52d0b990065de14ec`.
The proof base is `e7c0a0809fa8f65c0fb48132a879c6217a4630ea`.
The production, 17,580-byte dispatch, extraction, refusal, mutation,
browser and integration checks remain separate requirements.

| Input | Raw bytes | With runtime | SHA-256 of module |
| --- | ---: | ---: | --- |
| LLBC | 1,503 | 1,685 | `cd3b535a1d4f6d825db07665ed2394c63eaedb83196fbabf0a88bbdeacd6f8e5` |
| Aeneas | 1,718 | 1,900 | `76557141fccc32a938677bb50c83cd75707bfd522942f691908f95f9fdd27032` |

Both modules include checked addition. The replay also charges the 182 bytes
of `dist/scalar-add.mjs` against each 2,048-byte limit. The table identifies
the reviewed inputs. Lean compares the full syntax to the staged text.

## Combined gate

The full verification job runs the existing scanner tests and the 17,580-byte
certificate. It separately builds both optional control-flow profiles and
uses an isolated compact-control emitter to regenerate the two candidate
modules. The first emission uses the ordinary fresh LLBC and checked Aeneas
inputs. The proof replay independently extracts and emits both routes again.
The two JavaScript and declaration pairs must match. The integrated driver
requires the proof and compiler revisions to match the checkout, checks the
two reviewed byte digests and the size budget, then serves only accepted
artifacts to the unchanged scanner browser page for each frontend.
The workflow retains the proof and browser receipts. This does not switch
the production scanner or certify other compact-control output.

## Replay

Use the pinned Rust and Lean toolchains and a prepared Aeneas bundle with
Charon, its driver and the compiled Lean backend. The proof runner rebuilds
the scanner and exporter proof objects in a new directory. It takes the two
candidate JS files and their adjacent `.d.mts` files, a separate legacy
`dist` for runtime accounting and comparison, and the exact two compiler
executables. Use a fresh directory for each run. Keep the compiler build
outside the proof checkout.

```sh
# In a separate checkout containing the candidate or a combined integration
compiler_revision=$(git rev-parse HEAD)
cargo build --locked --jobs 1 --manifest-path emitter/Cargo.toml \
  --features backend-js/compact-control --bin scalar-unit-emit --bin scalar-unit-check \
  --target-dir "$compiler_target"

# In the proof checkout, with npm dependencies installed
node tools/test_compact_scanner.mjs \
  --compiler-revision "$compiler_revision" \
  --emitter "$compiler_target/debug/scalar-unit-emit" \
  --checker "$compiler_target/debug/scalar-unit-check" \
  --bundle "$bundle" --dist "$dist" --tsc "$PWD/node_modules/typescript/bin/tsc" \
  --candidates "$candidates" --out "$new_output"
```

`$candidates` contains `scanner-llbc.mjs`, `scanner-llbc.d.mts`,
`scanner-aeneas.mjs` and `scanner-aeneas.d.mts`. `$dist` contains
`scanner.mjs`, `scalar.mjs` and `scalar-add.mjs`. The runner does not write
to either input directory. It mirrors the existing scanner parity harness
in scratch space so its relative emitter binding resolves to the supplied
binary. Legacy code is used only as a comparison implementation.

Require exit zero and `complete: true` in the new `report.json`. The report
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
* `CompactScannerText` renders that same syntax with fixed helper, binding
  and public wrapper layouts. `CompactScannerArtifact.bytes_match` in
  `CompactScannerBytes.lean` uses kernel reduction against both `include_str`
  inputs. A separate binary preflight also rejects invalid UTF-8.
  `execute` accepts only the matching rendering for the selected route.
* `CompactScannerLoop` proves exit before index use and one step per byte.
  The loop has fuel for the final failed condition. `scan_implements_model`
  relates the public result to the generated Aeneas model on every stable
  slice of length at most `u32::MAX` and every incoming `u32` pair.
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
