# What the proofs prove

A Vetch translation certificate relates **a named export in specific
JavaScript bytes** to an Aeneas model. The result depends on the model,
the JavaScript semantics and the assumptions below.
[Translation validation](translation-validation.md) describes the checkers
and their different proof obligations.

## The claim

The ordinary `llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json` command
lowers Charon LLBC through shared Core IR and Oxc. It does not run Lean.
Certification requires a separate check of the emitted program. The old
`llbc-emit-js-legacy-reference` binary requires the `legacy-reference` Cargo
feature and supplies comparison data only. Production never falls back to it.

The direct command requires a fresh output name. If `out/lib.certified`
remains after you clean `out/lib.mjs` and `out/lib.d.mts`, the compiler
refuses to publish new bytes beside the old evidence. Choose another name
or use `tools/compile_crate.sh` to retire intact Vetch evidence during a
rebuild. Pass `--certify` to check the new module.

For a typical certified scalar export, the checker compares JavaScript
execution with the model extracted from the same LLBC.

1. **Values.** On the modeled encodings of valid Rust arguments, if the
   Aeneas model returns a value, the export returns its JavaScript encoding.
2. **Failures.** When the model reports a failure covered by `Claim`, the
   export throws. Strict checks include integer overflow, division by zero
   and modeled panic paths such as a failed `unwrap`. They do not specify
   the exception message.
3. **Entry guards.** Where a rejection theorem is generated, modeled inputs
   that fail the stated guard cause a throw. The generic rejection theorem
   covers `u8`, `u32`, `u64`, Boolean and byte-slice parameters.
   Signed, borrowed-text, record and payload arguments take a different
   path. Check the individual theorem for additional rejection claims.

### The Lean statement

[ValidateAeneasJsMain](../proof/ValidateAeneasJsMain.lean) generates certificates.
The standard tree comparison uses the following statements for export `X`.

| Theorem | What it says |
| --- | --- |
| `parses` | The embedded module sources parse with `JsCore.Parse` to the checked program. |
| `X_computes` | The symbolic executor `symExport` reads the export's tree from that program, up to canonicalization. |
| `X_checks` | `chkTop` or `chkTopK` accepts that tree against the source tree. |
| `source_eq` or its indexed variant | The source tree evaluates to the Aeneas model function. [ExportAeneasScalar](../proof/ExportAeneasScalar.lean) generates this separate proof. |
| `X_agrees` | The checked execution agrees with the model on the stated domain. |
| `X_rejects`, where provided | Inputs failing the formal entry guard lead to a throw. |

For example, after satisfying the hypotheses of `export_agrees`,
`export_agrees_single` or `export_agrees_k`, the conclusion has this shape.

```lean
(∀ r, model = .ok r →
   ∃ fuel w h, callExport fuel program entry "f" args = .ok (w, h) ∧ Returns tab (enc r) w h) ∧
(∀ err, model = .fail err → Claim tab.lax err →
   ∃ fuel, callExport fuel program entry "f" args = .error .thrown)
```

[JsCore.callExport](../proof/JsCore.lean) defines execution.
[Good and input](../proof/AeneasJsCoreRead.lean) and the
[GoodK and inputK variants](../proof/AeneasJsCoreCheck.lean) specify argument
values and their encodings. `Returns` relates a value to the result and
heap. For example, a `u32` is a Number, a `u64` is a BigInt, `None` is
`null`, `Some(x)` is `{ value: x }` and `Ok(x)` is
`{ ok: { value: x }, err: null }`. The vector clause describes a dense
array of related elements. Specialized checkers for moves, field updates
and maps have their own heap and ownership conditions.

### What the claim leaves out on purpose

- **Divergence and resources.** `∃ fuel` witnesses a finite execution for
  the covered model outcomes. It gives no time, stack or memory bound and
  makes no claim when the model diverges.
- **Out-of-bounds access and undefined behavior.** `Claim` excludes
  `arrayOutOfBounds` and `undef`. A separate theorem such as
  `export_bad_offset` for the checked byte-index fixture can establish an
  additional throw property for specific bytes.
- **Relaxed overflow.** `--lax` removes integer overflow from the required
  throws. The [scanner negative control](../tools/test_scanner_overflow_claim.py)
  compares this mode with the strict check on a deliberately unchecked add.
  A relaxed result cannot supply the strict overflow guarantee.

## What is trusted

The Lean kernel checks the proof terms, including the closed parsing and
translation checks. A valid proof can still describe the wrong model or
artifact if the inputs were selected incorrectly.

| Assumption | Scope and evidence |
| --- | --- |
| Rust, Charon and Aeneas | The generated model faithfully represents the intended Rust source, target and overflow settings. [Pinned toolchains](ci.md#pinned-inputs) and native differential tests help check this boundary. |
| JsCore semantics | The accepted subset agrees with the intended JavaScript environment. JsCore models bounded integer operations, rounding of selected products and exact BigInt operations. It can get stuck outside its domain. [Node differential tests](../tools/js_core_fuzz.mjs) sample the semantics. The full [semantic mutation suite](../tools/js_core_mutants.mjs) is a separate check. |
| JsCore parser | [JsCoreParse](../proof/JsCoreParse.lean) must read the checked sources as an engine would. The differential tests exercise accepted programs and deliberate parser refusals. |
| Page environment | The built-ins used by guards and operations are unmodified. Boundary objects satisfy the modeled data and aliasing assumptions. Hostile getters, proxies and patched prototypes are outside this model. |
| Artifact identity | The bindings, model and deployed JavaScript must be the intended ones. Compare the deployed bytes with the checked files. Bundling, rewriting or minifying the code requires a fresh check. |
| Lean | The kernel and the axioms on which each theorem depends must be sound. Inspect the generated claims and their `#print axioms` output. |

Imported modules count only when included in the checked program.
The installed counter and scanner each contain their own checked helpers.

### The DOM boundary (js-dom)

These proofs concern separate models and assumptions.

- **Guards.** [BrowserGuardsSound.guard_sound](../proof/BrowserGuardsSound.lean)
  relates modeled guard evaluation to `BrowserBoundary.decode` for guarded
  shapes. [Node checks](../tools/browser_guards_diff.mjs) compare printed
  guards against the model. `tools/proof_coverage.py` checks that each
  js-dom `dom_*` host import has a guarded entry in
  [BrowserBoundary](../proof/BrowserBoundary.lean).
- **Storage.** `BrowserBoundary.Storage.snapshot_roundtrip` proves a
  round trip for modeled snapshots. [Storage tests](../tools/browser_storage_diff.mjs)
  exercise agreement with JavaScript JSON operations. The application
  assumes storage returns the data it saved.
- **Shutdown.** [BrowserRuntimeSound](../proof/BrowserRuntimeSound.lean)
  proves shutdown properties of the runtime model, including clearing
  registrations and preventing callbacks after `stop`. [Runtime tests](../tools/browser_runtime_diff.mjs)
  compare the generated runtime with that model on a stub DOM.

## Reading the coverage report

With the pinned Lean toolchain on your path, run this from the repository root.

```sh
python3 tools/proof_coverage.py --json
```

The `certified` field is the number of **registered** source functions in
the [fixture inventory](../tools/proof_coverage.json). A source file and
function name count once even if both compiler inputs have a check. The
inventory reads the [fixture definitions](../tools/certify_aeneas_units.py).
The command also evaluates the Lean DOM registry and checks each host's
guard module and signature. A registry match alone gives no result for a
generated JavaScript module.

For comparison, [revision 24383a91](https://github.com/jonathanKingston/vetch/commit/24383a915b07fd4d81ffcd571137041a90ceeadf)
registered 206 of 342 local fixture functions. The [current inventory](../SYNTAX-ROADMAP.md#proof-backlog)
tracks the two compiler inputs and the remaining gaps. The denominator
excludes generated programs, external crates and browser host calls.

### Finding evidence for an export

1. Find the [verification run](https://github.com/jonathanKingston/vetch/actions/workflows/verify.yml)
   for the exact revision, including the temporary merge commit when testing a
   pull request. Check that **Pinned Linux certificates** ran and passed.
   Documentation-only changes may skip that job.
2. Download its `certificate-shard-log` artifact. Look up the fixture and
   export in `aeneas-fixture-manifest.json` and check the corresponding kernel
   result and mutation controls in `certificate-shard.log`. From a checkout
   of the tested revision, check the inventory with
   `python3 tools/certificate_report.py /path/to/aeneas-fixture-manifest.json --require-full`.
   A report summarizes one completed run. It cannot authenticate a manifest
   or replay Lean.
3. Compare the exact module and its imports with the files you plan to ship.
   Bundling, minification or a new build can change the checked bytes.
   The [translation checks](translation-validation.md) describe the assumptions
   that apply to each artifact.

## What is not covered

- **Compiler-wide correctness.** `python3 tools/proof_coverage.py --json`
  reports local fixture registrations by source. The `default` groups
  start from LLBC and the `compact` groups start from Aeneas units. Both
  use shared Core and compact control flow in the certificate job. They
  overlap. A registration is a test obligation. See the
  [remaining gaps](../tools/proof_coverage.json) and the
  [fresh kernel checks](ci.md#fast-development-feedback-and-timings).
  This ledger cannot measure the percentage of Rust syntax or real crates
  supported. The [registry fixtures](translation-validation.md#registry-fixtures)
  have separate checks for selected exports. They assume Cargo and Charon
  identified the intended package, features and definitions. Their claims
  do not extend to other functions in those crates.
- **Ordinary crate builds.** `tools/compile_crate.sh --certify` requests
  checks of the actual shared module produced with the same compact-control
  profile as an ordinary crate build. `OUTPUT.certified/report.json`
  records the LLBC and module digests, certified exports and reasons for
  unverified exports. `--certify=require` fails if any export remains
  unverified. The declarations and `UNVERIFIED` exports have no such proof.
- **Text and collections.** `AeneasByteSlices.as_bytes_observations`
  assumes successful UTF-8 decoding and relates length and checked byte
  reads. Separate tests exercise `TextEncoder`, mutable aliases and engine
  behavior. General `f64` computation is outside the generic checker.
- **Applications.** JsCore certificates cover the installed LLBC counter
  and scanner. The scanner also has a separate compact replay.
  [Todo invariants](../proof/TodoInvariants.lean)
  concern the Aeneas model. They do not certify the entire TodoMVC browser
  application, its host, rendering or DOM.
- **Async execution.** The [async proof example](../examples/async-proof-spike/README.md)
  starts its proof at the lowered synchronous model. The source transformation,
  native executor, JavaScript driver, scheduling and network require separate
  tests.

## Where to start reading

Start with [JsCore](../proof/JsCore.lean) and [its parser](../proof/JsCoreParse.lean),
then the [symbolic executor](../proof/JsCoreSym.lean) and
[soundness proof](../proof/JsCoreSymSound.lean). The [source language](../proof/AeneasScalar.lean),
[checker](../proof/AeneasJsCoreCheck.lean) and [source exporter](../proof/ExportAeneasScalar.lean)
show how a generated claim reaches the Aeneas function.
