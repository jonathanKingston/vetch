# Reproducible verification

`.github/workflows/verify.yml` runs in two tiers (see "CI tiers" below) on every
pull request, every push to `main` and manual dispatch: quick checks first, then
the entire existing suite (the pinned full gate). The full gate starts from a
clean Ubuntu 24.04 x86-64 checkout without pre-generated `dist/` files. CI caches
dependency downloads, not compiler build outputs or successful verification
results. The workflow uses read-only repository permissions and immutable action
SHAs.

Charon LLBC feeds the Rust ES-module emitter and Aeneas Lean model generation.
Opt-in scalar units, closed calls and immutable nominal records additionally pass
through validated Core IR and restricted Oxc builders; default output is unchanged.

## CI tiers

The required `Vetch merge gate` checks classification, compiler verification
and the website verdict. Website-only changes must pass Website checks and
may skip both compiler tiers. Mixed changes must pass all three jobs. For a
change outside the website, Website checks must be skipped. Missing, failed,
cancelled or unexpected results fail the gate.

### Website-only changes

`website/` is the source for the public Pages site, separate from the compiler's
`browser/` fixtures. An HTML, CSS or SVG-only change under `website/` (outside
`source/`, `vendor/` and `dist/`) gets the **Website checks** job without building
the compiler. The job validates the static pages, local links and resources, and
same-origin page policies. Any website JS, Wasm, bytecode, vendor, workflow or
compiler change still selects the usual full checks. A failing website job
also fails the existing verification check; it is not a bypass.

Preview locally with `python3 -m http.server --directory website`. Once the
website revision is green and merged, export that exact `website/` tree with
`git archive <main-commit>:website` for the `gh-pages` publishing PR. Include
renames and removals, not just new files. The publishing branch contains the
same files at its root; do not maintain separate website sources there.

Both tiers run on every pull request whatever its base (stacked PRs and drafts
included), every push to `main` and manual dispatch.

| Job | What it checks |
| --- | --- |
| `Classify changes` | Decides whether anything other than docs changed (`tools/ci_classify.sh`) |
| `Quick checks` (~7 min) | The Lean proof-coverage ratchet (`tools/proof_coverage.py`, see below), `tools/lint_rust.sh`, `validate.py rust`, `validate.py lean-models`, the validation tooling unit tests and `node --test tools/*.test.mjs`. Installs only Rust and Lean (`setup_ci.sh --quick`) |
| `Proof area (browser-proofs)` | Narrow PR-only path described below |
| `Pinned Linux verification` | Everything below |
| `Pinned Linux certificates` | Runs beside the full gate on a second runner: the build's prerequisites, then the certificate mutation tests and the fixture certificates (`certify_aeneas_units.py`), which `Pinned Linux verification` skips (`VETCH_BUILD_SHARD`) |

- The full gate waits for quick checks, so a broken lint or unit test reports in
  minutes without tying up a runner for the full suite. If quick checks or classification
  fail, the full gate job still starts and fails at once, so it can never show
  as passed (GitHub counts a *skipped* job as passing a required check).
- **Docs-only changes** skip both tiers. A change counts as docs-only when every
  changed file is `*.md`, `*.png`, `*.jpg` or `*.svg` outside `crates/` (crate
  READMEs are compiled into rustdoc, so they run doctests). Pull requests are
  classified on their whole diff against the base, not the last push.
- A newer push to the same branch or PR cancels the older run.
- The full gate is split over two runners. `tools/build.sh` reads
  `VETCH_BUILD_SHARD`: `main` skips the certificate mutation tests
  (`test_counter_validation.py`, `test_aeneas_generic.py`,
  `test_compact_scanner_certificate.py`, `test_scanner_overflow_claim.py`) and
  `certify_aeneas_units.py`; `certs` runs those plus the prerequisites they
  read and skips the other source-certificate checks and everything after the
  build; `all` (the default, for local runs) runs both. The merge verdict
  requires both jobs to pass.
- Pushes to `main` and manual runs include the Aeneas TodoMVC proof and
  browser replay (`verify.py --aeneas-todo`, about 18 minutes). To include
  them in a full PR check too, add `<!-- verify-aeneas-todo -->` to the PR
  description before opening it or pushing the next commit. Editing the
  description alone does not start a run. The marker leaves the change
  classifier and all required checks intact. A successful full PR run
  with the marker covers the demo without a second manual workflow.

The full Linux jobs independently generate the `fresh`, `ignore` and `identity`
Stores modules and declarations. Each hashes the same ordered list of export
names, byte lengths and SHA-256 values. The merge gate requires both receipts
from that workflow to match. An unsharded run compares the files directly.
For a local split run, give each job a fresh `VETCH_STORE_RECEIPT` path and
compare the receipts before accepting the combined run.

## Proof areas

A pull request whose every non-documentation change belongs to the browser
proof area can use its standalone checks instead of the full gate. The quick
tier runs first and uses the pinned Lean parser to read the headers of all
tracked Lean sources, including nested and generated files. An outside
importer, an unowned or removed path, an unreadable dependency graph, or a
mixed/compiler change selects full verification. The fast path does not
apply to pushes or manual runs; their existing routing stays unchanged.

The named merge verdict requires successful quick checks and the exact
selected job to succeed. A failed, cancelled or unexpectedly skipped area
cannot be counted as green. The area runs the same script used by the full
gate, with its own prerequisite build.

| Area | Files | Checks (standalone time) |
| --- | --- | --- |
| `browser-proofs` | `proof/BrowserRuntime*.lean`, `BrowserGuardsSound.lean`, `BrowserStorage.lean` and their Node differential tests and mutants | Lean proofs, guard/storage/runtime differential tests against the Lean models, 15 guard and 17 runtime mutants (~3 min after setup) |

To add an area: move its checks from `tools/build.sh` into
`tools/proof_areas/<name>.sh check`, add a `standalone` mode that builds only
what those checks read, and list its files in `tools/ci_areas.py`. Run the
area locally with `bash tools/proof_areas/<name>.sh standalone`.
## Lean proof coverage

New compiler features must ship with a Lean certificate, not only a native
differential test. `tools/proof_coverage.py` enforces this in the quick tier.

- A *feature function* is a top-level `pub fn` in a fixture that tests a compiler
  feature: every `tools/NAME.rs` that `verify.py` emits with `emit_fixture`, every
  `tools/NAME.rs` with a native differential test `tools/NAME_native.rs`, and every
  fixture in `tools/certify_aeneas_units.py`.
- It is *certified* when `certify_aeneas_units.py` lists it as an export. The full
  gate then emits it (compact-control emitter today), and the generic Lean checker
  must certify it, the kernel must accept the certificate and must refute every
  mutation. Output of any emitter counts.
- Every other feature function is listed in `tools/proof_coverage.json`
  (`unproved`). On a pull request, the check fails if that list gains an entry
  compared with the base commit, if the certified percentage drops, if an entry is
  now certified or gone and was not removed, or if a js-dom `dom_*` host import has
  no Lean-guarded call in `proof/BrowserBoundary.lean`.
- After certifying a function or deleting one, run
  `python3 tools/proof_coverage.py --write` and commit the ledger.
- For a change that adds no behaviour (such as a rename), add a
  `Proof-exempt: <reason>` trailer to a commit in the pull request. Ratchet
  failures then print as warnings. Ledger consistency errors still fail.

`python3 tools/proof_coverage.py` prints the current numbers. At introduction
(15 December 2026) it was 15 of 209 feature functions (7.2%) certified, and 196
of 196 js-dom host calls guarded.

## Pinned inputs

| Input | Pin |
| --- | --- |
| Rust and components | `rust-toolchain.toml`: `nightly-2026-11-25` |
| Charon and Aeneas | `nightly-2026.12.06-7d2dc39` release bundle; versions checked by `tools/build.sh` |
| Lean | `lean-toolchain`: `leanprover/lean4:v4.36.0` |
| Lean dependencies | The release bundle's `lake-manifest.json` revisions and matching Mathlib cache |
| Elan installer | `v4.5.0` |
| Oxc wrapper | `=0.162.0`; separate `crates/js-tooling/Cargo.lock` |
| Web IDL | DOM, HTML, UI Events and CSSOM View from curated `@webref/idl@3.86.0`, parsed by `weedle2=5.0.0` |
| Node / Python | `24.22.1` / `3.12.12` |
| TypeScript and npm formatter | `package-lock.json`, installed with `npm ci --include=dev` |
| Chromium | Chrome for Testing headless shell `131.0.6778.85`, Linux x86-64 |

`tools/setup_ci.sh` verifies SHA-256 digests before unpacking the Aeneas, Elan, and
Chromium archives. Updating a release requires reviewing its version and digest.
The Ubuntu runner image, system libraries, rustup bootstrap supplied by the runner,
and remote package services remain environmental dependencies: this is a pinned,
repeatable verification recipe, not a hermetic or bit-reproducible OS image.

### Certificate preflight

Run this from the PR checkout with Python 3.11+ and an unpacked bundle.
Use the same shell for the check and the build. The example assumes the
bundle's Lean dependencies are prepared and the output directory is fresh.

```sh
bundle=../aeneas-bundle
fixture=tools/fixtures/certify-crate
python3 -B tools/toolchain_preflight.py "$bundle" &&
  bash tools/compile_crate.sh --certify "$bundle" "$fixture" "$fixture/bindings.json" out/fixture.mjs
```

The first command reads the same local pins as the upstream watch. It
checks the active Rust compiler, Cargo, components and installed targets,
Charon's nightly and LLBC revision, Aeneas, Lean and Lake. It compares
tracked Cargo and npm lockfile SHA-256s to this PR's HEAD, including staged
edits. It prints the bundle's Lake manifest digest for comparison across
checkouts. Node and Python differences from CI are informational for this
local compiler check. The fixture can still report unverified exports.

On failure, stop before proof work. Check the intended revision and use
the matching toolchain and bundle. Review dependency changes explicitly.
Never rewrite locks, change the compilation target or downgrade pins to
get a cache hit. Compare digests across PRs alongside host, target, profile,
features and flags. Matching pins alone cannot establish that a compiled
cache is safe to reuse or that an export is certified.

## Dependency updates

- **Dependabot** (`.github/dependabot.yml`) opens weekly, grouped PRs for the
  Cargo lockfiles, `package-lock.json` and the pinned GitHub Actions. Each PR
  runs the full gate like any other.
- **Green Dependabot updates merge themselves.**
  `.github/workflows/dependabot-merge.yml` runs when "Verify compiler" finishes
  on a Dependabot PR. If the run passed, including the full pinned gate (not
  skipped), and the PR is one of the grouped updates (`cargo-minor-and-patch`,
  `npm-minor-and-patch`, `github-actions`) still at the verified commit, it
  squash-merges it and dispatches the gate on `main` (a merge made with
  `GITHUB_TOKEN` starts no push workflow). Major updates arrive as separate PRs
  and wait for review, as does the Aeneas toolchain bump. `main` has no
  required checks, which is why this does not use GitHub's auto-merge.
- **The Rust nightly is not updated on its own.** Charon links against rustc
  internals (`rustc-dev`), so the nightly must be exactly the one the pinned
  Charon was built for (`charon toolchain-version`, checked by
  `tools/build.sh`). The nightly, Charon, Aeneas and Lean only move together,
  by moving to a newer Aeneas release bundle. A newer Charon usually changes
  the LLBC JSON format, and the emitter accepts only its pinned Charon version
  (`emitter/src/compilation.rs`), so that update is a reviewed code change, not
  an automatic bump.
- **Upstream watch** (`.github/workflows/upstream-toolchain-watch.yml`, Mondays
  and on dispatch) runs `tools/upstream_toolchain_watch.py`, which compares the
  pins with the newest Aeneas release and what it pins. When the pins are
  behind it:
  - attempts the bump with `--apply`: records the new bundle's SHA-256 and
    replaces every old pin (Aeneas tag, Charon commit and version, nightly,
    Lean) in source, scripts, proofs and docs, leaving recorded `fixtures/` and
    `*.json` outputs alone. It force-pushes the result to
    `automation/aeneas-toolchain-bump`, opens or updates a draft PR, and
    dispatches the full gate on that branch (pushes made with `GITHUB_TOKEN`
    start no workflows, so the gate is started by `workflow_dispatch`). A green
    PR is ready for review; a red one usually means the LLBC format changed and
    the emitter and recorded fixtures need a person.
  - opens or updates one issue, "Upstream Aeneas toolchain update available",
    with the report, the PR link and the manual steps. It closes that issue
    once the pins match.

  Opening the PR needs "Allow GitHub Actions to create and approve pull
  requests" under Settings → Actions → General; without it only the issue is
  opened. Run the script locally (without `--apply`) to see the same report.
- Elan, Chromium, Node and Python are pinned by hand in `tools/setup_ci.sh` and
  the workflow, with digests, and are not watched.

## Checks retained

- `tools/js_core_fuzz.mjs` compares the shared JavaScript specification
  (`proof/JsCore.lean`) with Node on 3,000 random programs, the shipped counter
  and scanner modules, 200 calls of the shared LLBC counter, seven dense-array
  controls and 51 programs it must reject.
- `tools/rust_js_differential.mjs` runs 40 random crates in the supported Rust
  subset natively and through the default emitter (and 12 small ones through
  the shared backend), each with six boundary-value probe exports, and fails on any difference in value, type or panic.
- The JsCore symbolic executor (`proof/JsCoreSym.lean`) is proved sound once
  (`proof/JsCoreSymSound.lean`). For each counter build (LLBC with `scalar.mjs`,
  Core/Oxc, Aeneas scalar unit, shared two-root LLBC unit) the kernel parses
  the generated bytes, checks both exports compute the tree Aeneas exported
  and derives the model theorems and bounds. `tools/test_counter_validation.py`
  requires 16, 13, 14 and 13 mutations respectively to be refused. The last
  group runs serially. It distinguishes parser, computation and stale-byte
  failures and treats resource limits as errors.
- The scanner (`scanner.mjs` with `scalar-add.mjs`) goes through the same
  executor: `proof/ScannerCheck.lean` proves its loop tree implements the Aeneas
  scanner model, the kernel checks that the executor computes that tree from
  the bytes, and `tools/test_counter_validation.py scanner` requires 23
  mutations to be refused.
- The pinned `rustfmt` and Clippy check the counter crate, emitter, both browser
  crates, the isolated Oxc/Core IR/JS backend crates, and the standalone host and
  scanner. Clippy treats warnings as errors
  and rejects debug macros, unfinished implementations, and undocumented
  unsafe blocks.
- The isolated Oxc wrapper requires printed modules to reparse to the same AST,
  ignoring source locations and redundant parentheses. Tests construct ASTs,
  inspect scope resolution, reject syntax errors, and independently check/execute
  generated JavaScript in Node. The opt-in scalar path uses Oxc through the same restricted builders.
- The scalar Core IR tests cover validation, exhaustive byte arithmetic, full-width
  integer/cast boundaries and ordered branch/block execution. Initial Lean scalar
  range/error/cast models are checked with warnings as errors; they do not verify
  the Rust validator or interpreter.
- The isolated checked-u32-add JS backend is compared with the Core interpreter,
  native Rust and a BigInt oracle in Node. Its AST-built helper and abstract
  straight-line lowering models are checked separately in Lean; the concrete
  Rust/Oxc/native-JS correspondence remains unproved.
- Lean scalar lowering/printing proofs and Aeneas counter bounds proofs.
- The opt-in Core counter path also has fresh renamed
  LLBC/native/Core/Node parity, full-width counter comparisons, refusal regressions
  and a functional Chromium document exercise the path.
- A generated scalar corpus compares native Rust, the Core interpreter and five
  JavaScript output modes. Lean checks generic scalar block/function lowering in
  the abstract semantics, including instruction order and branch transfers.
- Checked scalar exports compared with BigInt over 49 operand pairs.
- Native Rust versus emitted JavaScript over 30 transitions per entry point and
  JavaScript scalar-input rejection.
- TypeScript checking of generated declarations.
- Regenerating all 52 `js-dom` bindings and comparing their signatures with
  the independently checked Lean contract. The browser fixtures cover every
  generated call, including element and window listener teardown, wrong-kind
  and stale handles, attributes and input state, focus, and composed adapters.
- Todo model regressions against native Rust for the shipped module and all four
  combinations of readable and compact locals (with owned collections enabled).
  All four add-only runtime combinations must explicitly refuse Todo's non-add
  scalar operations. Each admitted profile also runs four fixed seeds
  of 600 actions against an independent JavaScript behavior model, checking every
  return value, filtered view, saved snapshot and detached copy after each action.
- Chromium TodoMVC editing, routing, reload/persistence recovery, single and bulk
  actions (including empty filtered views), later event-loop callbacks and DOM
  listener cleanup.
- An opt-in LLBC build uses the current browser workspace extraction and both
  public exports. Two fresh emissions must agree byte for byte and typecheck
  against production. Chromium runs the unchanged page and compares all seven
  private callbacks, nested dispatch, storage, DOM errors and listener cleanup.
  A separate renderer check injects failures. The build manifest and Chromium
  receipts are under `target/browser-fixtures/todo-shared-llbc/revised-*`.
- With `--aeneas-todo`, the revised app also runs through the private Aeneas
  integration. A fresh extraction includes both roots, the JSON code and
  seven callback targets. Lean checks the source equations, selected imports,
  role and teardown bytes, and mutations. The shared backend uses these roles
  together with the original Charon closure for borrows, helper lowering and
  observable host effects. The resulting JS and declarations must reproduce
  twice, match the separate LLBC build, and pass the same strict TypeScript
  and Chromium checks. See `target/browser-fixtures/todo-shared-aeneas/revised-*`
  for the role, build and browser receipts. The source checks leave general
  translation preservation and the imported host and library behavior open.
- A separate opt-in LLBC check builds the original browser TodoMVC from the
  Git revision in `tools/fixtures/original-todo-revision`. The same archived
  inputs feed both emitters. CI requires repeatable shared JavaScript and
  TypeScript declarations, the original browser replay, and matching
  observations for 13 named ABI controls. The production browser check above
  continues to build and run the current checkout.
- The original Aeneas TodoMVC gate uses that same archived revision and Charon
  output. It regenerates Lean with the pinned Aeneas release and applies the
  fixture's exact printer and borrowed-text linkage patches. The gate kernel
  checks the mount closure, stable storage role, event roles, and ordered drain
  witnesses, including byte and source forgery controls. It then emits all three
  exports, checks repeatable JavaScript and declarations, and runs the original
  Chromium replay, 13 ABI comparisons, and a listener host-exception check.
  Reports and browser receipts are kept with the CI artifact.
- Unsupported Rust remainder rejected by the emitter.
- A real Chromium DOM, npm formatter import, both counter bounds, explicit and
  bounds-check panic paths, and counter clicks after the next event-loop turn.
  A second fresh Chromium document serves the original counter demo using
  just the two LLBC/Core/Oxc modules. It verifies their hashes first.
  The inventory and browser receipts live in the same directory under
  `target/retirement-*`.
- A clean Git diff for regenerated, tracked proof artifacts.

CI fails on any stage failure. The suite's output is retained as an Actions
artifact, including on verification failure. Dependency-install failures remain
visible in the corresponding Actions step logs.

Run `bash tools/lint_rust.sh` by itself for the Rust checks. The browser and
scanner use item-level lint expectations when the suggested Rust lowers to a
shape outside the supported LLBC subset. The gate reports stale expectations
as errors. The verification suite separately exercises the intentionally
unsupported Rust fixtures and checks the generated bindings and proof artifacts.

## Reproduce on Linux x86-64

From a clean checkout, install Node and Python at the versions above, rustup, and
the Ubuntu system libraries listed in the workflow. Then:

```sh
bash tools/setup_ci.sh /path/to/empty-toolchain-folder
source /path/to/empty-toolchain-folder/env.sh
bash tools/lint_rust.sh
npm ci --include=dev
python3 tools/prepare_proof.py "$AENEAS_DIR"
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME" --chrome-no-sandbox --aeneas-todo
git diff --exit-code -- proof/generated
```

The headless browser uses `--no-sandbox` in the isolated CI job; the suite's
ordinary local browser invocation can retain the browser sandbox.

The default compiler subset retains the assumptions documented in `README.md`,
`EMISSION-PROOF.md`, and `TRANSLATION-VALIDATION.md`. The opt-in scalar subset,
artifact-specific certificates and outstanding general/native-JavaScript proof
obligations are documented in `emitter/SCALAR-CORE.md`. The fixed helper bytes are
interpreted using mathematical primitive contracts, not proved ECMAScript semantics.


PR 6 also runs complete scalar units from both frontends, fresh renamed Rust →
Aeneas fixtures with varied signatures, exact functional-source/JSON certificates,
and the counter artifact certificates and mutation checks. A separate
Chromium document loads both units and TypeScript checks both declarations.
See `emitter/SHARED-UNITS.md` for the precise admission and open proof obligations.


## Fast development feedback and timings

`tools/verify.py` remains the complete verification entry point, with all existing
checks enabled. CI still runs strict lints, the complete suite and generated-proof
reproducibility. Focused commands are development checks, not merge approval.

```sh
# No Aeneas bundle or browser required:
python3 tools/validate.py rust                 # all four compiler crate suites
python3 tools/validate.py rust --crate ast     # restricted builders / Oxc
python3 tools/validate.py rust --crate core    # validator / interpreter
python3 tools/validate.py rust --crate js      # Core-to-Oxc lowering
python3 tools/validate.py rust --crate emitter
python3 tools/validate.py lean-models          # eighteen fresh Core/model checks

# Each integration command first runs the existing full build, including proofs.
# This is deliberately slower than unit checks: there is no stale-build bypass.
python3 tools/validate.py build --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py records --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py calls --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py branching --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py signed_float --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py payload_enum --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py result_try --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py bit_ops --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py wrapping_checked --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py compare_not --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py const_items --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py ranges --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py iterators --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py closures --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py collections --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py unwrap --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py generics --aeneas-dir "$AENEAS_DIR"
python3 tools/validate.py scanner --aeneas-dir "$AENEAS_DIR"

# Unchanged full gate, with optional machine-readable diagnostic timings:
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME" \
  --timings-json target/validation-timings.json
python3 -m unittest discover -s tools -p test_validation_tooling.py -v
```

`lean-models` compiles CoreScalar, CoreUnsignedValues, LlbcUnsigned, CoreInitialization, CoreRecords,
CoreRecordStorage, CoreStorageEffects, CoreArrays, CoreRecordPaths, CoreCalls, CoreControl, ScalarCallLinking, CoreAddJs, CoreScalarJs, ScalarBitOps, ScalarWrapping, ScalarCompare, ScalarRanges, ScalarIterators and ScalarUnwrap in
order into a fresh temporary directory. It does not check Aeneas source/byte
certificates, extraction or browsers. Each focused success explicitly identifies
itself as not the full merge gate. Focused checks write only in their own checkout
and temporary directories; do not run them concurrently with another build in the
same checkout.

Both entry points print monotonic wall-clock timings and accept `--timings-json`.
The JSON schema is `{ "schema": 1, "records": [{ "name": "…", "seconds": 0.0,
"status": "passed" }] }`. Failures and interrupts record `failed` and propagate;
the report is written in a `finally` block (a forced process kill cannot write it).
Records can overlap: full-suite, integration and command records are nested and
must not be summed. `build.sh` additionally prints three phase durations to stderr
for core models/runtime, extraction/JavaScript and source certificates/fixtures.
These shell durations remain in the log, not as separate JSON records. CI uploads
the JSON report beside the verification log even when verification fails.
Timings describe validation overhead, not generated-program performance.

The Pinned Linux verification job prints a heartbeat for in-flight timed commands
(`VETCH_VERIFY_HEARTBEAT_SECONDS`), plus started/finished build phases and a completed
group count during live-index checks. The heartbeat says a command is still
running, not that it is advancing, and the group count applies only to live-index.
For the scalar/word/tagged fixture drivers, an expected Lean rejection gets a one-line
pass only after checking the intended theorem and rejection. Their full diagnostics
are retained in `expected-lean-rejections.log` in the normal verification artifact.
Unexpected output still appears in the main verification log.

## Dependency cache boundaries

- setup-node caches npm's package-download store keyed by `package-lock.json`;
  `npm ci --include=dev` still runs and verifies package integrity.
- Cargo caches registry indexes, package archives and Git object databases. The
  exact key includes runner OS/architecture, all Cargo lockfiles and the Rust pin.
  No broad fallback keys or target directories are restored; locked builds/tests
  and Clippy still run.
- The pinned toolchain archive cache includes runner OS/architecture and the setup
  script/Rust/Lean pins. `setup_ci.sh` checks every restored archive against its
  hardcoded SHA-256 before extraction. Missing/corrupt entries are downloaded to a
  partial file, verified and renamed only on success. Every run unpacks afresh and
  installs/checks the pinned tools. Rust/Lean installations and prepared Mathlib
  build outputs are not cached by this change.
- `dist/`, generated proof artifacts, local `.olean` files and test outcomes are
  never restored from these caches. A cache hit does not skip any merge check.

Cold/warm CI savings have not been benchmarked. The phase measurements should guide
any later incremental Lean build or bounded parallelism work.

### Per-command diagnostic profiles

The complete Linux gate exports `VALIDATION_PROFILE_JSONL` and preserves the
append-only schema-1 `certificate-timings.jsonl` with its normal verification log.
The source-certificate phase wraps each existing top-level Lean/Node/Python
command without changing its arguments, order, working directory or environment.
Compilation-unit successful subprocess calls also record durations. Expected
kernel/exporter/compiler refusals time the entire strict helper, including its
pre/post artifact-absence checks. A passed refusal row means the intended strict
rejection and all applicable absence checks completed; resource/process errors,
wrong diagnostics and artifact violations record failure and propagate. The
underlying guards and process results are unchanged. Parent/child durations
overlap and must not be summed. These records are diagnostics and never replace
a proof, admission check or subprocess result. The wrapper accepts an argument
array, never a shell expression, and preserves normal failure and signal identity.

This ports only the remaining profiling portion of original PR #51 (`0cdeeb6`);
its compositional closed-call byte witnesses and coherent-forgery controls already
landed through the compiler stack, and PR #77 separately landed the PR #48 tooling.
No new timing comparison or current compiler performance improvement is claimed.
No compiler/model/runtime source, proof budget or cache policy changes here.

## Fresh compiled Aeneas exporter and bounded batches

The shared-backend stack reuses the exporter setup from PR #52. Each fresh
`build.sh` stage compiles `ExportAeneasScalar.lean` after its model dependencies;
`RunAeneasScalar.lean` imports that staged module. Single-declaration, closed-call,
loop/product, nominal-record and refusal callers use the compiled entry point.
The direct source entry remains available for equivalence checks. No compiled
exporter, mutable reification state or proof success is cached across builds.

The three basic signature requests and 26 sequencing requests run as two bounded
same-module batches. Each request keeps its original output files and separate
kernel check. A batch admits 1..256 argument lists for one imported immutable
source environment, starts fresh per-request reification state, and reports an
explicit exit code/error for each request. Refusal does not skip later requests.
Malformed, empty, oversized and cross-module manifests fail before processing.

The reuse regression compares source, compiled-single and batch JSON/certificate
bytes, then independently checks each positive certificate. It also covers
actual extracted record/product loops: a valid request, a public-product refusal
that registers aggregate types, then a different valid request. Comparing the
last result against fresh single exports detects leaked layout or matcher state.
Invalid batch tests use fresh sentinel output paths to detect early writes.
All existing mutation, native/Core/Oxc/legacy, declaration and browser checks
remain. This changes setup and request scheduling, not source/byte proof
statements or compiler admission. The current integration carries no new timing
claim. The inherited77 profiling/download-cache implementation remains intact.
