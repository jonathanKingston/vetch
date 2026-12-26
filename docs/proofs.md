# What the proofs prove

This page says what a Vetch Lean certificate establishes, what it assumes,
and what it does not cover. [Translation validation](translation-validation.md)
has the full technical detail; this is the short version to read first.

## The claim

A certificate is about one exported function in one emitted JavaScript file.
It is not a proof that the compiler is correct in general. A certificate applies
to the output checked in that run.

In plain English, for a certified export `f` compiled from the Rust function
`rust_f`:

1. **Same answer.** For every argument list that encodes valid Rust values of
   the parameter types, if `rust_f` returns `r`, then calling `f` returns the
   JavaScript encoding of `r`.
2. **Same panics.** If `rust_f` panics with an integer overflow, a division by
   zero or an explicit `panic!`/`unwrap` failure, then `f` throws.
3. **Bad inputs are refused.** For scalar and byte-slice parameters, any other
   JavaScript arguments (wrong type, out of range, missing) make `f` throw. Record parameters do not have this claim yet.

"Returns `rust_f`'s answer" is measured against the Lean model that Aeneas
extracts from the same Rust source in the same build, not against a model
written by hand.

### The Lean statement

The generic checker writes one certificate per module
(`proof/ValidateAeneasJsMain.lean` generates it). For each export with id `X`
it contains:

| Theorem | What it says |
| --- | --- |
| `parses` | The exact bytes of every module, embedded in the certificate as strings, parse with `JsCore.Parse` to `program`. |
| `X_computes` | The symbolic executor `symExport` reads a tree from the export in `program`. |
| `X_checks` | The checker `chkTop` (or `chkTopK` for record parameters) accepts that tree against the tree Aeneas exported for the Rust function. |
| `source_eq` | The Aeneas tree evaluates to the Aeneas model function, written by `ExportAeneasScalar`. |
| `X_agrees` | The claim above, in the form shown below. |
| `X_rejects` | Inputs that fail the entry guards make the export throw (scalar and byte-slice parameters only). |

`X_agrees` is an instance of `AeneasJsCoreCheck.export_agrees` (or
`export_agrees_single`/`export_agrees_k`), which is proved once for every tree
the checker accepts:

```lean
(∀ r, model = .ok r →
   ∃ fuel w h, callExport fuel program entry "f" args = .ok (w, h) ∧ Returns tab (enc r) w h) ∧
(∀ err, model = .fail err → Claim tab.lax err →
   ∃ fuel, callExport fuel program entry "f" args = .error .thrown)
```

The definitions you need to read to know what this means:

- `JsCore.callExport` (`proof/JsCore.lean`): the meaning of calling an export.
- `AeneasJsCoreCheck.Returns`: how each Rust value is encoded in JavaScript.
  For example, a `u32` is the same number, `None` is `null` and
  `Some(x)` is `{ value: x }`, `Ok(x)` is `{ ok: { value: x }, err: null }`, `u64` is a BigInt, `String` is the
  same string and `Vec` is a fresh array.
- `AeneasJsCoreCheck.Claim`: which panics must become throws (see below).
- `AeneasJsCoreRead.Good` and `input`, or `GoodK`/`inputK`: which argument
  lists the claim covers.

### What the claim leaves out on purpose

- **Partial correctness.** If the Rust function does not terminate, nothing
  is claimed. `∃ fuel` means that the export returns after finitely many steps
  when Rust does. It says nothing about time, stack depth or memory.
- **Out-of-bounds panics.** `Claim` excludes `arrayOutOfBounds`. When Rust
  would panic on an out-of-range index, the certificate does not claim that
  JavaScript throws. Emitted code must guard the read itself.
- **Undefined behaviour.** `Claim` excludes `undef`.
- **`--lax` mode.** With `--lax`, any JavaScript `+` may stand for a checked
  Rust addition, and overflow is then not claimed to throw. No build script
  passes `--lax`; only `tools/test_scanner_overflow_claim.py` uses it, to show
  that the default refuses an unchecked add.

## What is trusted

The kernel checks every step from the embedded bytes to the Aeneas model.
The Rust emitters, the certificate generator and the Python drivers are not
trusted for correctness: if they produce something wrong, the kernel refuses
the certificate. The certified result is still only as good as the following.

| Assumption | What it means | How it is tested |
| --- | --- | --- |
| Rust, Charon and Aeneas | The Aeneas Lean model means what the Rust source means. The Rust nightly, Charon and Aeneas are pinned (`rust-toolchain.toml`, [CI](ci.md)). | Native comparison tests (`tools/*_native.rs`, `tools/compare.mjs`) run the same fixtures as native Rust and as emitted JavaScript. |
| JsCore semantics | `proof/JsCore.lean` gives the accepted JavaScript subset the meaning a real engine gives it. Numbers are integers, exact up to 2^53. It is stuck where it does not model JavaScript. | Every build runs `tools/js_core_fuzz.mjs`, which compares it with Node on 3,000 random programs and 200 calls of each shipped counter and scanner, and checks 88 programs it must reject. `tools/js_core_mutants.mjs` plants 23 semantic bugs and requires each to be caught; it is run by hand, not in CI. |
| JsCore parser | `proof/JsCoreParse.lean` reads the bytes as the program a real engine would load. A parser bug would make the theorem about a different program. | Fail-closed by design (explicit semicolons, canonical numerals, escape-free strings, load-time errors). Covered by the same fuzzing. |
| Page environment | `undefined`, `Number`, `Uint8Array`, `Array.isArray`, `Object.hasOwn` and the error constructors are the unmodified built-ins. Nothing else changes the module's state between calls. | Not tested. Hostile or patched pages are out of scope. |
| Shipped bytes | The file you deploy is the file whose bytes were embedded in the certificate. | The driver reads the file it certifies. To check a deployment, replay the build and compare files byte for byte. A bundler or minifier produces a different program with no certificate. |
| Lean | Lean 4's kernel and its standard axioms (`propext`, `Quot.sound`, `Classical.choice`) are sound. | `proof/` has no `axiom` declarations, no `sorry` (certificates are checked with warnings as errors) and no `native_decide`. Certificates print `#print axioms` for their main theorems. |

`dist/scalar.mjs` is not in this list. It is generated by
`proof/ScalarEmitMain.lean`, and for a certified export it is parsed and
executed like any other module, so the certificate covers it.

### The DOM boundary (js-dom)

These are separate proofs with their own trusted base:

- **Guards.** Every guard in `dom-checked.mjs` is printed from a Lean value
  (`proof/BrowserGuards.lean`). `BrowserGuardsSound.guard_sound` proves that a
  guard accepts a value exactly when `BrowserBoundary.decode` accepts it, and
  throws a `TypeError` otherwise. Trusted: that each guard expression prints
  to JavaScript with the meaning `Test.eval` gives it (compared with Node by
  `tools/browser_guards_diff.mjs`), and that boundary values are plain data
  with no getters, proxies or edited prototypes.
  `tools/proof_coverage.py` requires every `dom_*` host import to have a
  matching name in `proof/BrowserBoundary.lean`. This name check does not
  execute the guards or check their proofs.
- **Storage.** `BrowserBoundary.Storage.snapshot_roundtrip` proves that every
  snapshot Rust saves reads back the same. Trusted: that the Lean `print` and
  `parse` agree with `JSON.stringify` and `JSON.parse` where they answer
  (`tools/browser_storage_diff.mjs`), and that `localStorage` returns what it
  was given.
- **Runtime shutdown.** `proof/BrowserRuntimeSound.lean` proves that after
  `stop`, no listener, timer or fetch from the app remains and no callback
  runs. This is proved about a Lean model of the runtime, not about the
  JavaScript. `tools/browser_runtime_diff.mjs` compares the real generated
  runtime with the model on a stub DOM.

## Reading the coverage report

From the repository root, run `python3 tools/proof_coverage.py --json`.

**Registered** means the [certificate driver](../tools/certify_aeneas_units.py)
lists the export in `FIXTURES`. The [coverage script](../tools/proof_coverage.py)
calls this count `certified`. It counts each source file and function name
once, even when both emitters are registered. It reads no build results and
runs no Lean checks.

For example, at [commit 24383a91](https://github.com/jonathanKingston/vetch/commit/24383a915b07fd4d81ffcd571137041a90ceeadf),
206 of 342 feature functions (60.2%) were registered. The default emitter
had 86 and compact-control had 130, with 10 in both. The [ledger](../tools/proof_coverage.json)
listed the remaining 136 under `unproved`. These figures describe the fixture
corpus. They give no percentage for your crate or for compiler correctness.

**Evidence for a particular export** comes from a successful certificate
check for that revision and emitter. To check a CI result:

1. Find the [verification run](https://github.com/jonathanKingston/vetch/actions/workflows/verify.yml)
   for the exact commit tested. A pull request may test a temporary merge
   commit. Check that **Pinned Linux certificates** ran and passed. A green
   merge gate alone can mean the job was skipped.
2. In that run's `certificate-shard-log` artifact, find the fixture and
   export in `aeneas-fixture-manifest.json` and the matching `certified`
   line in `certificate-shard.log`. Use the driver at that revision to
   identify the emitter. The driver prints the line after Lean accepts the
   certificate. A failed job can also upload a partial log.
3. If the evidence is missing, the registration alone leaves the result
   unknown. For deployment, compare the shipped modules byte for byte with
   the checked files. The manifest records export names and mutation checks,
   not the identity of the deployed files.

## What is not covered

- **Your crate, by default.** `tools/compile_crate.sh` does not certify
  anything unless you pass `--certify`. With `--certify`, a certified export
  is served from a module written by the compact-control emitter, not the
  default emitter. The facade `OUTPUT.mjs` that re-exports it, the
  TypeScript declarations and every `UNVERIFIED` export are not covered.
- **Demo apps.** Of the shipped demos, only the counter builds and the
  Markdown scanner are certified. TodoMVC's emitted JavaScript has no
  source-to-JavaScript proof; `proof/TodoInvariants.lean` proves properties
  of its Aeneas model only. Host code (`host.mjs`, D3, DOM rendering) is
  not covered.
- **The browser.** No proof says that V8, SpiderMonkey or JavaScriptCore
  implement ECMAScript, or covers resource exhaustion in a real browser.
- **Floats.** JsCore has no IEEE-754 model, so no `f64` result is certified.

## Where to start reading

The generic certificate path is 29 files in `proof/`. In order:
`JsCore.lean` (semantics), `JsCoreParse.lean` (parser), `JsCoreSym.lean`
(symbolic executor) and `JsCoreSymSound.lean` (its soundness),
`AeneasScalar.lean` (the Aeneas tree language), `AeneasJsCoreCheck.lean`
(the checker, `Returns`, `Claim` and `export_agrees`) and
`ExportAeneasScalar.lean` (how `source_eq` is written). The rest of `proof/`
holds the counter and scanner validators, the DOM boundary proofs above and
older per-feature models.
