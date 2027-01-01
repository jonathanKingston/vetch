# Reproducible verification

[Verify compiler](../.github/workflows/verify.yml) classifies every pull
request, push to `main` and manual dispatch. The full gate uses two clean
Ubuntu 24.04 x86-64 checkouts without pre-generated `dist/` files. CI caches
dependency downloads and starts verification afresh. The workflow uses
read-only repository permissions and immutable action SHAs.

The default `llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json` command
lowers Charon LLBC through shared Core IR and Oxc. Aeneas supplies Lean
models and a second frontend to the shared backend. Certification checks
specific outputs. The checks below describe gate requirements. See a
completed workflow's logs and artifacts for results on a particular commit.

## CI tiers

Require **Vetch merge gate** on an up-to-date pull request. The
[merge verdict](../tools/ci_merge_gate.sh) always evaluates classification
and the exact combination of completed and skipped jobs. It refuses
failures, cancellations, missing results and unexpected skips.

| Route | Required after successful classification |
| --- | --- |
| Documentation only | Quick checks, the proof area and both pinned jobs must all be skipped. |
| Browser proof area on a pull request | `Quick checks` and `Proof area (browser-proofs)` must pass. Both pinned jobs must be skipped. |
| Full | `Quick checks`, `Pinned Linux verification` and `Pinned Linux certificates` must pass. The proof area must be skipped and the two Stores receipts must match. |

[Classify changes](../tools/ci_classify.sh) compares the whole pull request
against its base, or the before and after commits of a push. Only `*.md`,
`*.png`, `*.jpg` and `*.svg` outside `crates/` qualify as documentation.
Crate READMEs can enter rustdoc tests. Unknown history and manual dispatch
select code checks. New runs cancel older ones in the same concurrency group.

`Quick checks` enforces the fixture registration rule, checks TypeScript
tooling, installs the pinned Rust and Lean tools, plans the proof route,
and runs Rust lints and tests, Std-only Lean models and Python and Node
tooling tests. This includes tests of the syntax batch, certificate
scheduler, async validation, composition inventory and toolchain preflight.
The full jobs wait for this stage. A prerequisite failure causes the
pinned jobs to fail before their expensive setup.

The full gate splits `tools/build.sh` using `VETCH_BUILD_SHARD`.

- `main` runs under `tools/verify.py` in `Pinned Linux verification`.
  It builds and installs the package, checks the main proof artifacts
  and runs the integration, native, browser and package comparisons.
  CI checks `proof/generated` for tracked changes and new untracked files.
- `certs` runs in `Pinned Linux certificates`. It independently rebuilds
  the prerequisites, runs the counter and scanner mutation suites,
  `test_aeneas_generic.py` and `certify_aeneas_units.py`, and requires a
  fresh fixture manifest. It stops before package installation.
- `all` is the local default. It combines both build phases. Run
  `tools/verify.py` for the integration checks that follow the build.

Full push and manual runs include `verify.py --aeneas-todo`. To include
these additional Aeneas TodoMVC checks in a full PR run, add
`<!-- verify-aeneas-todo -->` to the PR description before opening it or
pushing the next commit. Editing the description alone does not trigger
the workflow or change its routing.

The full Linux jobs independently generate the `fresh`, `ignore` and `identity`
Stores modules and declarations. Each hashes the same ordered list of export
names, byte lengths and SHA-256 values. The merge gate requires both receipts
from that workflow to match. An unsharded run compares the files directly.
For a local split run, give each job a fresh `VETCH_STORE_RECEIPT` path and
compare the receipts before accepting the combined run.

## Proof areas

A PR or a forward push to `main` whose every non-documentation change belongs
to the browser proof area can run its standalone checks instead of the full gate. The quick
tier runs first and uses the pinned Lean parser to read the headers of all
tracked Lean sources, including nested and generated files. An outside
importer, an unowned or removed path, an unreadable dependency graph, or a
mixed/compiler change selects full verification. Pushes inspect the whole event
before/after diff and require an ancestor before SHA, a matching checkout, and
an unchanged area runner. Uncertain history and manual runs always use full
verification. The main-only TodoMVC replays still run on full main pushes,
including any change to their generated browser substrate, fixture pins, or
verification tooling; area-owned files have no outside consumers (checked by
the validation tooling tests).

The area runs the same script used by the full gate, with its own
prerequisite build.

| Area | Files | Checks |
| --- | --- | --- |
| `browser-proofs` | `proof/BrowserRuntime*.lean`, `BrowserGuardsSound.lean`, `BrowserStorage.lean` and their Node differential tests and mutants | Lean proofs, guard/storage/runtime differential tests against the Lean models, 15 guard and 17 runtime mutants |

To add an area, move its checks from `tools/build.sh` into
`tools/proof_areas/<name>.sh check`, add a `standalone` mode that builds only
what those checks read, and list its files in `tools/ci_areas.py`. Run the
area locally with `bash tools/proof_areas/<name>.sh standalone`.

## Lean proof coverage

New compiler features should ship with Lean certificates and native
differential tests. In the quick tier, `tools/proof_coverage.py` enforces
the registration rule for new functions in the local fixture inventory.
The full certificate job checks actual proofs.

- A *feature function* is a top-level `pub fn` or `pub const fn` in a local
  Rust fixture. The inventory includes `tools/NAME.rs` files emitted by
  `verify.py` with `emit_fixture` or paired with `tools/NAME_native.rs`,
  plus local sources in `tools/certify_aeneas_units.py`.
- `FIXTURES` registers the function for a checker run. The ledger's `default`
  profile counts `DEFAULT_EMITTER` groups, which start from LLBC using
  `llbc-emit-js`. Its `compact` profile counts groups that start from Aeneas
  using `scalar-unit-emit`. Both use the shared backend with compact control
  flow. The ledger counts a function once even if it
  appears on both paths. Registration alone says nothing about the result of
  a run. The full gate requires actual kernel acceptance of the positive
  certificates and rejection of each applicable bad edit.
- Every other feature function is listed in `tools/proof_coverage.json`
  (`unproved`). On a pull request, the check fails if that list gains an entry
  compared with the base commit, if the registration percentage drops, if an entry is
  now registered or gone and was not removed, or if a js-dom `dom_*` host import has
  no matching guard and signature. The command evaluates the bindings exported
  by [BrowserBoundary](../proof/BrowserBoundary.lean) using the pinned Lean
  toolchain. It checks the guard module name and the signature shape.
  See [reading the coverage report](proofs.md#reading-the-coverage-report) for
  the certificate log and manifest.
- After registering a function or deleting one, run
  `python3 tools/proof_coverage.py --write` and commit the ledger.
- For a change that adds no behaviour (such as a rename), add a
  `Proof-exempt: <reason>` trailer to a commit in the pull request. Ratchet
  failures then print as warnings. Ledger consistency errors still fail.

`python3 tools/proof_coverage.py` prints the current numbers. The `--json`
report separates registrations by source and emitter, including the overlap.
The denominator excludes nested methods, generated Rust snippets, ordinary
example crates and `REGISTRY_FIXTURES` from third-party packages. DOM
guards are counted by host name. Neither figure measures Rust syntax
coverage or the outcome of a Lean run.

For a completed certificate run, download `certificate-shard-log`. It
includes `aeneas-fixture-manifest.json` and `aeneas-fixture-coverage.json`.
Recreate the latter in the checkout that produced the manifest.

```sh
python3 tools/certificate_report.py --require-full aeneas-fixture-manifest.json
```

Omit `--require-full` to inspect a focused run. Check `omitted_exports`
and `exports_without_mutations` separately. Registry exports stay outside
the local function count. The report checks what the manifest records.
Only a fresh certificate run checks the proofs and the changed programs.

## Pinned inputs

| Input | Pin |
| --- | --- |
| Rust and components | `nightly-2026-11-25` in `rust-toolchain.toml` |
| Charon and Aeneas | `nightly-2026.12.28-f06cd91` release bundle checked by `tools/build.sh` |
| Lean | `leanprover/lean4:v4.38.0-rc2` in `lean-toolchain` |
| Lean dependencies | The release bundle's `lake-manifest.json` revisions and matching Mathlib cache |
| Elan installer | `v4.5.0` |
| Oxc wrapper | `=0.164.0` with a separate `crates/js-tooling/Cargo.lock` |
| Web IDL | DOM, HTML, UI Events and CSSOM View from curated `@webref/idl@3.86.0`, parsed by `weedle2=5.0.0` |
| Node / Python | `24.22.1` / `3.12.12` |
| TypeScript and npm formatter | `package-lock.json`, installed with `npm ci --include=dev` |
| Chromium | Chrome for Testing headless shell `131.0.6778.85`, Linux x86-64 |

`tools/setup_ci.sh` verifies SHA-256 digests before unpacking the Aeneas, Elan, and
Chromium archives. Updating a release requires reviewing its version and digest.
The Ubuntu runner image, system libraries, rustup bootstrap supplied by the runner,
and remote package services remain environmental dependencies. These pins do not reproduce the
entire operating system image.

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
local compiler check. This toolchain check is distinct from the
`certificate-preflight` command below. The crate command checks the same
shared compact-control module as an ordinary crate compile. See
`out/fixture.certified/report.json` for per-export results and the module
and LLBC digests. `--certify=require` fails on any unverified export.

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
  and wait for review, as does the Aeneas toolchain bump.
- **The Rust nightly is not updated on its own.** Charon links against rustc
  internals (`rustc-dev`), so the nightly must be exactly the one the pinned
  Charon was built for (`charon toolchain-version`, checked by
  `tools/build.sh`). The nightly, Charon, Aeneas and Lean only move together,
  by moving to a newer Aeneas release bundle. A newer Charon can change
  the LLBC JSON format. The emitter checks its pinned Charon version
  (`emitter/src/compilation.rs`), so updates require code review.
- **Upstream watch** (`.github/workflows/upstream-toolchain-watch.yml`, Mondays
  and on dispatch) runs `tools/upstream_toolchain_watch.py`, which compares the
  pins with the newest Aeneas release and what it pins. When the pins are
  behind, the workflow takes two actions.
  - It attempts the bump with `--apply`, records the new bundle's SHA-256 and
    replaces every old pin (Aeneas tag, Charon commit and version, nightly,
    Lean) in source, scripts, proofs and docs, leaving recorded `fixtures/` and
    `*.json` outputs alone. It force-pushes the result to
    `automation/aeneas-toolchain-bump`, opens or updates a draft PR, and
    dispatches the full gate on that branch (pushes made with `GITHUB_TOKEN`
    start no workflows, so the gate is started by `workflow_dispatch`). A green
    PR is ready for review. A red one can mean the LLBC format changed and
    the emitter and recorded fixtures need a person.
  - It opens or updates one issue, "Upstream Aeneas toolchain update available",
    with the report, the PR link and the manual steps. It closes that issue
    once the pins match.

  Opening the PR needs "Allow GitHub Actions to create and approve pull
  requests" under Settings → Actions → General. Without it only the issue is
  opened. Run the script locally (without `--apply`) to see the same report.
- `tools/setup_ci.sh` pins Elan and Chromium archives by digest. The
  workflow pins Node and Python versions. These updates are manual.

## Checks retained

- The browser build uses shared Core IR → Oxc for compiled Rust. Leave
  `JS_BACKEND` unset or set it to `shared`. The two verification shards
  use private stages. The main shard publishes the browser package in
  `dist/` and the differential inputs in `target/legacy-reference/dist/`.
  The installer removes any old `dist/default` directory in the same
  rollback-protected transaction.
- [CLI parity](../tools/cli_parity/README.md) uses the feature-gated
  `llbc-emit-js-legacy-reference` binary as a differential reference.
  [Package comparison](../tools/cli_equivalence/README.md) also checks
  against a separate, pinned historical Git tree. Neither reference is
  a production fallback. The no-flag compiler, `--shared` compatibility
  adapter and packaged commands have distinct admission policies.
- `tools/js_core_fuzz.mjs` compares [JsCore](../proof/JsCore.lean) with Node
  on 3,000 random programs and 200 calls each of the shared LLBC counter,
  reference counter and reference scanner. Fixed controls include dense
  arrays, bit operations and required parser refusals. The full
  30-mutant semantics campaign is a [separate local check](translation-validation.md#one-javascript-specification-jscore).
- The JsCore symbolic executor has a [soundness proof](../proof/JsCoreSymSound.lean).
  Counter certificates check the shared two-root module under each of its
  three installed names and the separate Aeneas scalar unit.
  `tools/test_counter_validation.py` checks the prescribed parser,
  computation and stale-byte failures.
  A resource limit cannot count as a successful refusal.
- The same executor checks the self-contained scanner in `dist/scanner.mjs`.
  [ScannerCheck](../proof/ScannerCheck.lean) relates its loop tree to the
  model. The installed scanner and its declarations must match a fresh
  compact-control LLBC emission byte for byte. The [compact replay](../tools/verify_compact_scanner.py)
  checks LLBC and Aeneas scanner certificates, respectively 22 and 24
  negative controls, and both browser replays.
- Native comparisons exercise example crates and selected definitions
  from [locked dependencies](../tools/crate-parity/Cargo.toml). The full
  gate exercises the crate compiler with and without certification.
  The [async proof example](../examples/async-proof-spike/README.md) includes
  sequential awaits. The full gate compares polls and normal drops against
  optimized coroutine LLBC extracted with the same pinned bundle. It tests
  both shared profiles and Chromium, then checks the compact-control module
  in Lean with mutation controls.
  Its proof starts at the lowered synchronous model. With `--chrome`, the
  verifier also checks the demo page and its controls in a temporary
  directory. Add `--demo SITE` to keep a standalone copy. Keep compiler
  artifacts and timing reports outside the site.
  The [two-poll experiment](../examples/async-proof-spike/README.md#one-suspension-and-resumption)
  checks exact Linux x86-64 inputs and runs separately from CI.
- The pinned `rustfmt` and Clippy check the counter crate, emitter, both browser
  crates, the isolated Oxc/Core IR/JS backend crates, and the standalone host and
  scanner. Clippy treats warnings as errors
  and rejects debug macros, unfinished implementations, and undocumented
  unsafe blocks.
- The isolated Oxc wrapper requires printed modules to reparse to the same AST,
  ignoring source locations and redundant parentheses. Tests construct ASTs,
  inspect scope resolution, reject syntax errors, and independently check/execute
  generated JavaScript in Node. The shared backend uses these restricted builders.
- The scalar Core IR tests cover validation, exhaustive byte arithmetic, full-width
  integer/cast boundaries and ordered branch/block execution. Initial Lean scalar
  range/error/cast models are checked with warnings as errors. They do not verify
  the Rust validator or interpreter.
- The isolated checked-u32-add JS backend is compared with the Core interpreter,
  native Rust and a BigInt oracle in Node. Its AST-built helper and abstract
  straight-line lowering models are checked separately in Lean. The concrete
  Rust/Oxc/native-JS correspondence remains unproved.
- Lean scalar lowering/printing proofs and Aeneas counter bounds proofs.
- The counter checks include renamed LLBC inputs, native/Core/Node
  comparisons, full-width arithmetic, refusal regressions and a Chromium page.
- A generated scalar corpus compares native Rust, the Core interpreter and
  JavaScript output profiles. Lean checks generic scalar block/function lowering in
  the abstract semantics, including instruction order and branch transfers.
- The Lean-generated scalar runtime helpers are compared with a BigInt
  oracle over 49 operand pairs.
- Native Rust versus emitted JavaScript over 30 transitions per entry point and
  JavaScript scalar-input rejection.
- TypeScript checking of generated declarations.
- The build regenerates `js-dom` bindings and checks signatures against
  the Lean contract. Browser fixtures exercise element and window listener teardown, wrong-kind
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
- The revised LLBC application uses the current browser workspace extraction and both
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
- A separate LLBC comparison builds the original browser TodoMVC from the
  Git revision in `tools/fixtures/original-todo-revision`. The same archived
  inputs feed both emitters. CI requires repeatable shared JavaScript and
  TypeScript declarations, the original browser replay, and matching
  observations for 13 named ABI controls. The production browser check above
  continues to build and run the current checkout.
- With `--aeneas-todo`, the original Aeneas TodoMVC gate uses that same archived revision and Charon
  output. It regenerates Lean with the pinned Aeneas release and applies the
  fixture's exact printer and borrowed-text linkage patches. The gate kernel
  checks the mount closure, stable storage role, event roles, and ordered drain
  witnesses, including byte and source forgery controls. It then emits all three
  exports, checks repeatable JavaScript and declarations, and runs the original
  Chromium replay, 13 ABI comparisons, and a listener host-exception check.
  Reports and browser receipts are kept with the CI artifact.
- `verify_unsupported` requires the intended diagnostics and checks that
  no files are published for the `rotate_left`, closure callback,
  unsupported match, owned drop and `Result::unwrap_err` fixtures.
  Supported unsigned remainder operations have positive arithmetic tests.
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
the Ubuntu system libraries listed in the workflow. Use a checkout
containing both the [pinned TodoMVC revision](../tools/fixtures/original-todo-revision)
and the [comparison compiler revision](../tools/cli_equivalence/archive_oracle.sh).
CI provides separate checkouts when those commits are outside the local history.
Run from the repository root.

```sh
bash tools/setup_ci.sh /path/to/empty-toolchain-folder
source /path/to/empty-toolchain-folder/env.sh
bash tools/cli_equivalence/prefetch_oracle.sh
bash tools/lint_rust.sh
npm ci --include=dev
python3 tools/prepare_proof.py "$AENEAS_DIR"
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME" --chrome-no-sandbox --aeneas-todo
git diff --exit-code -- proof/generated
test -z "$(git ls-files --others --exclude-standard -- proof/generated)"
```

The isolated CI job uses `--chrome-no-sandbox`. Local runs can omit that
flag to retain the browser sandbox. The commands above reproduce the
unsharded integration gate. The quick checks are separate.

[Proof boundaries](proofs.md), [translation validation](translation-validation.md)
and [shared units](../emitter/SHARED-UNITS.md) explain which generated bytes
are checked, which Lean models are abstract and what remains trusted.

## Fast development feedback and timings

Use the shortest applicable checks while editing. Batch related changes
before checking certificates, rerun failed selections, then run the full
gate. A focused pass cannot supply the merge verdict.

Before a repeated `main` or `all` build starts its browser fixtures, the
build moves previous outputs for 69 fixed and six resettable fixture
directories into a fresh
`target/browser-fixtures-previous-*` directory. Scanner and Todo keep
their own histories. Allow space for earlier evidence. Historical receipts
retain their original absolute paths.

```sh
# Local checks without an Aeneas bundle or browser
python3 tools/validate.py rust                 # all four compiler crate suites
python3 tools/validate.py rust --crate ast     # restricted builders / Oxc
python3 tools/validate.py rust --crate core    # validator / interpreter
python3 tools/validate.py rust --crate js      # Core-to-Oxc lowering
python3 tools/validate.py rust --crate emitter
python3 tools/validate.py rust --crate core --crate js  # both suites in order
python3 tools/validate.py lean-models          # 22 fresh Core/model checks
python3 tools/validate.py lean-models --model ScalarRanges --model CoreByteBoundsReuse

# Native/JS checks. Use one command for the cases changed in an edit.
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" \
  --case assertions --case ord_methods --case option_predicates --case const_items
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case examples --case crates
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --timings-json target/syntax.json
python3 tools/validate.py async --aeneas-dir "$AENEAS_DIR"

# Diagnose the selected exports and edits in one interpreter before proving them.
python3 tools/validate.py certificate-preflight --aeneas-dir "$AENEAS_DIR" \
  --fixture ConstItems.max_distance --fixture OptionPredicates --jobs 2

# Fresh certificates for individual exports or complete fixture groups.
python3 tools/validate.py certificates --aeneas-dir "$AENEAS_DIR" \
  --fixture ConstItems.max_distance --fixture OptionPredicates --jobs 2
python3 tools/validate.py certificates --aeneas-dir "$AENEAS_DIR" --fixture CheckedAdd

# Each integration invocation starts with a fresh build.
python3 tools/validate.py records --aeneas-dir "$AENEAS_DIR" --with-suite calls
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

# All Python tooling tests, including coverage and mutation accounting
python3 -B -m unittest discover -s tools -p 'test_*.py'

# Full gate with optional machine-readable diagnostic timings
python3 tools/verify.py --aeneas-dir "$AENEAS_DIR" --chrome "$CHROME" \
  --timings-json target/validation-timings.json
python3 -m unittest discover -s tools -p test_validation_tooling.py -v
python3 -m unittest discover -s tools -p test_syntax_batch.py -v
python3 -m unittest discover -s tools -p test_certify_fixture_parallel.py -v
```

Repeat `--crate` to run selected Rust crates once each in first-requested order.
For integration checks, repeat `--with-suite` to share one fresh build within a
single command. The validator checks the Charon and Aeneas versions first.
The build still checks its own pins. Each selected suite gets a separate
temporary directory and environment. A failure stops the batch. The next
invocation rebuilds its prerequisites.
Integration suites reject `VETCH_BUILD_SHARD=certs` because it stops before
installing the runtime files. Syntax, async and certificate checks keep their
own entry points and proof requirements.

`lean-models`, `syntax`, `certificate-preflight` and `certificates` default
to two workers. Use `--jobs 1` for a serial reference or if memory is tight.
The full build uses `VETCH_LEAN_BUILD_WORKERS=2` for the 65 static model
checks. Of those, 29 produce `.olean` files. The build then overlaps scanner checks with independent JsCore builds. Set
`VETCH_LEAN_BUILD_WORKERS=1` to keep these stages serial. The two lanes
join before the differential tests. The full fixture driver reads
`VETCH_AENEAS_FIXTURE_WORKERS` and defaults
to one worker. CI selects two on pull requests and pushes. Manual dispatch
uses one unless `parallel_aeneas_fixtures` is enabled. Use `python3 tools/validate.py --help` for
names. Omitting a selector runs all groups in that suite.

The live index, record, functional fixture and TodoMVC checks can overlap
independent groups when both worker settings allow two and there is at
least 9 GiB of estimated available memory. Each group uses one Lean thread.
The [memory check](../tools/aeneas_parallel.mjs) can count up to half the
clean, unmapped file cache on a supported Linux cgroup v2 host. It falls
back to Node's memory estimate when counters are missing. On failure the
driver stops scheduling groups and saves the outstanding results before
it exits. Set either worker count to one to reproduce the serial order.

The [functional fixture driver](../tools/aeneas_functional_suites.mjs) runs
three groups in build order. The first checks 28 fixtures from consumed
values through paired reads. After the serial sections check, eight mixed
and payload fixtures finish before the payload module reads their reports.
Then seven dispatch and edit fixtures finish before the companion checks.
Field arithmetic, field paths, sections and field stores retain their serial
8192 MiB kernel budgets.

Each group uses the same build's staged Lean modules, pinned Aeneas bundle
and emitter binaries. Each fixture needs a fresh directory and a complete
report from its own kernel, mutation and parity checks. The driver collects
expected rejection logs in build order and joins both workers before the
next command. Measure elapsed time with the `functional fixtures`,
`payload fixtures` and `edits fixtures` rows. Child timings can overlap.

- **`syntax`** checks the pinned toolchain and builds the shared emitter
  binaries needed for the selected cases once per batch. It compares native
  Rust and generated modules and checks boundaries, declarations,
  compositions and expected refusals. Use `--case typed_host --case host_callbacks`
  to check the host ABI and callback registration without browser or certificate
  setup. Include `--case crates` for the locked dependency comparisons. Independent groups get separate temporary
  directories and finish even when another group fails. The final diagnostic
  gives a command to rerun just the failed groups. This cycle needs the
  pinned Rust, Charon, Lean and Node setup and npm dependencies for TypeScript.
  It skips Aeneas translation and Mathlib builds. For the separate dependency
  survey see [the syntax roadmap](../SYNTAX-ROADMAP.md#cross-check-with-real-crates).
- **`async`** compares the lowered task examples with native behavior.
  The [async guide](../examples/async-proof-spike/README.md) gives the separate
  browser, mutation and Lean commands.
- **`lean-models`** computes the transitive local imports of the requested
  Std-only models. It builds into a fresh temporary directory, admitting a
  model to the next group only after its dependencies succeed. The tooling
  tests compare the dependency table with headers read by Lean.
- **`certificate-preflight`** accepts the same selectors and uses the same
  fresh extraction, JavaScript and edits as `certificates`. It interprets
  the checks in a single batch. Lake only builds record, text move and
  text map checks when selected. Switching selections rechecks each newly
  needed import. Preflight skips the per-export kernel proofs and refuses
  `VETCH_AENEAS_FIXTURE_MANIFEST`. See
  [focused feedback](translation-validation.md#focused-feedback-before-checking-certificates).
- **`certificates`** needs a prepared, pinned Aeneas backend. Specify the
  fixture name, optionally followed by a dot and a Rust export name.
  A fixture and its members can appear together. Each export runs once on
  the specified emission path. The normal Charon and Aeneas source scope
  stays intact. The harness regenerates source artifacts, emitted modules,
  positive certificates and mutations and checks the results in Lean.
  `--fixture CheckedBits` checks signed bit operations and shift panics.
  `--fixture SignedArithmetic` checks addition, subtraction, negation and
  a two-stage offset. `--fixture SignedOrder` checks comparisons and a
  three-literal match. `--fixture ClosureOnce` exercises a closure with
  two integer captures. These checks run against the compact shared module.
  `--fixture CheckedOptions` checks all signed and unsigned 32-bit inputs to
  four consumers of `checked_add` and `checked_sub`, including their private
  `Option` storage. `--fixture SignedDivision` checks the exact quotient and
  both panic branches. `--fixture CheckedDivision` checks signed `checked_div`
  on every input, including zero divisors and signed overflow.
  `--fixture CheckedUnsigned` covers unsigned `checked_div`, `checked_rem`
  and `checked_mul`, including products beyond exact binary64 integers.
  `--fixture SignedProduct` checks signed multiplication and both overflow
  bounds. `--fixture CheckedProduct` checks its `Option` result and fallback.
  `--fixture SignedUnwrap` covers `checked_mul(...).unwrap_or(-1)` and
  `Result::unwrap` with its negative-input panic.
  `--fixture SignedWrapping` checks signed wrapping addition, subtraction
  and multiplication. `--fixture CollectionText` checks four text functions
  with explicit models for the library operations. `--fixture CollectionPop`
  covers `pop_twice`, including checked multiplication and addition.
  The following selectors exercise the six registry groups.

  `--fixture NomPredicates` checks all seven selected byte classifiers.
  `--fixture MinimalLexical` selects the three mask exports.
  `--fixture PhfDisplace` checks the four-argument `displace` function.
  `--fixture PhfPtrhash` selects `fast_reduct32` and `hash_pilot`.
  `--fixture VsimdHex` checks all inputs of `vsimd::hex::unhex`.
  `--fixture OxcHints` checks both Oxc branch hints with an explicit
  no-op model for the external `core::hint::cold_path` call.
  All six registry groups run in the full certificate job. When selected together,
  they share one [locked native comparison](../tools/crate_parity.py).
  Each certificate uses the LLBC and JavaScript from that comparison.
  Selecting one export retains the complete module for its group.
  The syntax batch and full integration job also run the native checks
  independently. See [registry proof scope](translation-validation.md#registry-fixtures).
  `VETCH_AENEAS_FIXTURE_MANIFEST` may point at a fresh absolute filename
  for the completed inventory. Do not reuse that path across runs.
  Each group records elapsed time. If a group fails, independent groups
  finish and the runner prints a command to repeat the failed selections.

The two fixture commands and `compile_crate.sh --certify` share the local
Lake project in `target/fixture-checker`. It uses the selected bundle's
package directory. Lake rehashes inputs and follows transitive imports.
Preflight can reuse its compiled diagnostic driver after this check.
The fixture certificate gate still stages a fresh driver for each run.
A file lock prevents a simultaneous rebuild from replacing checker modules
while another batch uses them. Treat the checkout, bundle and local build
directory as trusted. No previous pass or mutation verdict is consumed.
The full `build.sh` proof stage remains fresh and independent of this
development project. Run integration builds separately from focused edits
in the same checkout. Give simultaneous crate builds separate output
directories. The lock covers the checker libraries only.

Use `--timings-json` with `tools/validate.py` or `tools/verify.py` to compare
wall-clock timings. For preflight, compare the extraction stages separately
from the interpreted checks. A fast diagnostic can still fail when the
kernel checks source equations or exact bytes.

Each schema-1 JSON report contains a `records` array. Entries record
`name`, `seconds` and `status`. Failures and interrupts record `failed`
and propagate. The report is written in a `finally` block. A forced process
kill can prevent it from being written. Full-suite, integration and command
records can overlap and must not be summed. `build.sh` prints three phase
durations to stderr
for core models/runtime, extraction/JavaScript and source certificates/fixtures.
These shell durations appear only in the log. CI uploads
the JSON report beside the verification log even when verification fails.
Timings measure validation overhead.

Both pinned Linux jobs print a heartbeat for in-flight timed commands
(`VETCH_VERIFY_HEARTBEAT_SECONDS`) and report build phase boundaries. The main job
also counts completed groups during live-index checks. The heartbeat only
confirms that the process is still running. Use group counts or the saved
timings to assess progress.
For the scalar/word/tagged fixture drivers, an expected Lean rejection gets a one-line
pass only after checking the intended theorem and rejection. Their full diagnostics
are retained in `expected-lean-rejections.log` in the normal verification artifact.
Unexpected output still appears in the main verification log.

## Dependency cache boundaries

- setup-node caches npm's package-download store keyed by `package-lock.json`.
  `npm ci --include=dev` still runs and verifies package integrity.
- Cargo caches registry indexes, package archives and Git object databases. The
  exact key includes runner OS/architecture, all Cargo lockfiles and the Rust pin.
  No broad fallback keys or target directories are restored. Locked builds/tests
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

Both pinned jobs set `VALIDATION_PROFILE_JSONL` and preserve append-only schema-1
profiles alongside their logs. Use `certificate-timings.jsonl` for the main job
and `certificate-shard-timings.jsonl` for certificate mutations and fixture groups.
With two workers, fixture groups overlap. Use their parent command's
elapsed time for the wall-clock cost of that stage.
The source-certificate phase times the individual Lean, Node and Python
commands. Independent groups can finish out of order. Within a fixture, the
command arguments, working directory and check order stay fixed.
Compilation-unit successful subprocess calls also record durations. Expected
kernel/exporter/compiler refusals time the entire strict helper, including its
pre/post artifact-absence checks. A passed refusal row means the intended strict
rejection and all applicable absence checks completed. Resource/process errors,
wrong diagnostics and artifact violations record failure and propagate. The
underlying guards and process results are unchanged. Parent/child durations
overlap and must not be summed. These records are diagnostics and never replace
a proof, admission check or subprocess result. The wrapper accepts an argument
array, never a shell expression, and preserves normal failure and signal identity.

## Fresh compiled Aeneas exporter and bounded batches

Each fresh `build.sh` stage compiles `ExportAeneasScalar.lean` after its model
dependencies. `RunAeneasScalar.lean` imports that staged module. Single-declaration, closed-call,
loop/product, nominal-record and refusal callers use the compiled entry point.
The direct source entry remains available for equivalence checks. No compiled
exporter or proof verdict from an earlier full run is consumed by this stage.

`certify_aeneas_units.py` batches requests from a single immutable source
module. It compiles `ValidateAeneasJsMain.lean` once per invocation for the
`RunValidateAeneasJs.lean` entry point. Both workers share this read-only
generator. Every positive certificate gets an independent kernel check.
For `Loops`, `Stores`, `Paths` and `Fields`, at most five edits of one export
share the same imports. Each starts with a fresh command state and must fail
at the expected source location. Parser controls must be refused before
semantic checking. See [translation validation](translation-validation.md).

Closed-call fixtures also load the source model with the staged exporter.
This saves one model import per exporter invocation. Four measured exports
used 9.67 CPU seconds, down from 49.17, with the same 42 kernel
claims and two expected refusals. These figures measure the exporter alone.

The three basic signature requests and 26 sequencing requests run as two bounded
same-module batches. Each request keeps its original output files and separate
kernel check. A batch admits 1..256 argument lists for one imported immutable
source environment, starts fresh per-request reification state, and reports an
explicit exit code/error for each request. Refusal does not skip later requests.
Malformed, empty, oversized and cross-module manifests fail before processing.

The reuse regression compares source, compiled-single and batch JSON/certificate
bytes, then independently checks each positive certificate. It also covers
actual extracted record/product loops by placing a public-product refusal
that registers aggregate types between two different valid requests. Comparing the
last result against fresh single exports detects leaked layout or matcher state.
Invalid batch tests use fresh sentinel output paths to detect early writes.
The same source and byte proof obligations apply to the batched requests.
