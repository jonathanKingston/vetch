# CLI parity and diagnostic checks

The [default compiler](../../emitter/src/main.rs) accepts three positional
paths and lowers LLBC through shared Core and Oxc. The `--shared` switch
selects an older, explicit binding policy on the same backend. This audit
compares that policy with direct compilation units and a separate legacy
reference. The matrix also checks the default command directly. The
[syntax suite](../verify_syntax.py) exercises it across the Rust fixtures.

## Choose a command

| Command | Purpose |
| --- | --- |
| `llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json` | Compile an application or library with the current selection and host rules. |
| `llbc-emit-js --shared INPUT.llbc OUTPUT.mjs BINDINGS.json` | Exercise the compatibility adapter. Its explicit options include paired compilation, host policies and canonical output. |
| `scalar-unit-emit llbc INPUT.llbc MANIFEST.json OUTPUT.mjs` | Select roots and exports directly, including each export’s function ID. |
| `llbc-emit-js-legacy-reference` | Generate differential controls. Cargo requires the [`legacy-reference` feature](../../emitter/Cargo.toml) to build this binary. |

The default command never launches the reference or retries an error with
the historical printer. The [package comparison](../cli_equivalence/README.md)
also builds a separate compiler from a pinned Git tree. These two reference
builds have different provenance and some diagnostics differ.

## Run locally

Use the pinned Rust toolchain, wasm32 target, Charon bundle, Lean and Node
on a 64-bit host. Prepare the locked Cargo cache, the commit listed in
[original-todo-revision](../fixtures/original-todo-revision) and dependencies
from `npm ci --include=dev`. Run from the repository root with an isolated
Cargo target and a new run directory whose parent exists.

```sh
node --test tools/cli_parity/checks.test.mjs
bash tools/cli_parity/run.sh "$AENEAS_DIR" "$ISOLATED_TARGET" "$NEW_RUN"
```

The [runner](run.sh) includes the fast tests. It builds offline with one
Cargo job, extracts both target widths and both browser workspaces, and
regenerates the checked runtime inputs. It writes `$NEW_RUN/audit/report.json`
after the checks pass. The counter site lives under `audit/site`. Each
TodoMVC revision has a separate `audit/{original,revised}/site` with its
bundled application and locked CSS. This local audit stages files without
installing them into the repository’s `dist` or starting Chromium.

## Try the default compiler

The runner leaves usable inputs and binaries. Use new output names for
each request. The default compiler emits a JavaScript module and its
sibling `.d.mts` file.

```sh
emit="$NEW_RUN/bin/llbc-emit-js"
i="$NEW_RUN/inputs"
out="$NEW_RUN/default"
mkdir "$out"
"$emit" "$i/counter.llbc" "$out/counter.mjs" bindings.json
"$emit" "$i/host.llbc" "$out/host.mjs" bindings.json
"$emit" "$i/todo.llbc" "$out/todo.mjs" todo-bindings.json
```

The exact [project bindings](../../bindings.json) span separate counter
and host invocations. For the hosted input the compiler checks the embedded
[counter policy](../../counter-host-bindings.json), source declaration
identities and signatures. Arbitrary imports in a custom table cannot grant
host access. The [registry](../../emitter/src/shared_profiles.rs) also
recognizes reviewed DOM, optional-text and named callback policies.

For an ordinary unhosted scalar module, `{}` is a valid starting table.
`export_only` lists Rust function names before renaming. `exports` maps
those names to JavaScript exports. A selected function may call retained
private helpers. Unknown selections and duplicate public names fail, as
does a callable export named `then`, which would interfere with dynamic
import. See [shared conformance](../../emitter/SHARED-CONFORMANCE.md) for
the limits of each interface.

## Try the adapter

The compatibility adapter checks the entire binding table across one or
two inputs. In this request the two modules share one table and one
explicit host policy.

```sh
mkdir "$NEW_RUN/pair"
"$emit" --shared "$i/counter.llbc" "$NEW_RUN/pair/counter.mjs" bindings.json \
  --with "$i/host.llbc" "$NEW_RUN/pair/host.mjs" \
  --host-bindings counter-host-bindings.json
```

For one adapter input, omit `--with` and supply only the bindings used by
that module. The counter alone needs `{"exports":{"update_count":"update"}}`
to retain its public name. The adapter checks unambiguous crate-level
normal functions. It permits `export_only` on a single input and rejects
unconsumed renames or imports. Only one hosted unit may consume the explicit
authority. The adapter checks every requested module before opening files.
On an ordinary write failure it removes its own new files and preserves
preexisting files. Publication across files is not crash-atomic.

## Opt in to canonical output

Put `--canonical-output` immediately after the bindings path in an adapter
command. This allows extended profiles and shared output spelling. Plain
`--shared` rejects add-only, scalar-root and local formatting options.
The no-flag compiler accepts its own extended profiles without this switch.

```sh
out="$NEW_RUN/canonical"
mkdir "$out"
"$emit" --shared "$i/scanner-host.llbc" "$out/scanner.mjs" scanner-bindings.json --canonical-output
"$emit" --shared "$i/counter.llbc" "$out/counter-core.mjs" core-counter-bindings.json --canonical-output

printf '%s\n' '{"imports":{},"host_signatures":{}}' > "$out/no-hosts.json"
"$emit" --shared "$i/todo.llbc" "$out/todo.mjs" todo-bindings.json --canonical-output \
  --host-bindings "$out/no-hosts.json" --wire-views --external-views

p="$i/revised/dom-bindings.json"
"$emit" --shared "$i/revised/todo-dom.llbc" "$out/todo-dom.mjs" "$p" --canonical-output \
  --host-bindings "$p" --wire-views --external-views

printf '%s\n' '{"owned_collections":true}' > "$out/values.json"
"$emit" --shared "$i/payload_enum.llbc" "$out/payload.mjs" "$out/values.json" \
  --canonical-output --owned-payloads
```

| Adapter request | What the audit checks |
| --- | --- |
| `readable_locals`, `compact_locals` | The audit binary uses one ordinary backend build. Local flags do not link extra code generators into it. |
| `checked_add_only` | One complete unhosted module with only checked u32 addition as arithmetic. Reject partial selection, private normal functions and other operations. |
| `scalar_core_root` | Check a selected public scalar root on a 64-bit target. Emit the entire selection together, including the real mutable counter root. |
| Scalar signatures | Plain admission covers u32, bool, byte slices, unit and supported record layouts. Canonical admission adds i32 and f64. The adapter’s public unsigned restrictions differ from those of the default compiler. |
| `--owned-payloads` | One unhosted module with `owned_collections`. Check the payload codecs and declarations. |
| `--host-bindings POLICY --wire-views --external-views` | One module with `owned_collections`. Require the empty imports and signatures table for unhosted views. Hosted DOM views require one of two reviewed table digests and agreement on imports, signatures, callback state, selection and export names. |

The DOM example produces the module pair. A browser application also needs
the generated adapter, entry point and, for the revised application, Web IDL
module. [dom.mjs](dom.mjs) checks these dependencies and recreates both
bundles. The revised policy includes two unused capabilities. The comparison
keeps those entries without synthesizing calls. Changes to a generated table
require review before changing its pin.

## Interpreting a run

The strict [matrix](verify.mjs) covers 536 invocations, including repeated
profiles and unsupported inputs. The 157 emissions and 379 refusals break
down as follows.

| Command | Emissions | Refusals |
| --- | ---: | ---: |
| `llbc-emit-js --shared` including canonical cases | 54 | 174 |
| `llbc-emit-js` without a mode flag | 4 | 3 |
| `scalar-unit-emit llbc` | 38 | 174 |
| `llbc-emit-js-legacy-reference` | 61 | 28 |

The direct unit total includes `wrong-index`, which selects an export outside
the requested roots. Count by command in `report.json` to include this
standalone refusal alongside the cases under `direct/`.

Each of the 228 adapter invocations also runs with an empty `PATH` in an
[isolated Rust executable](isolate.mjs). Its dependency trace includes
the shared adapter and excludes the CLI driver and old printer. It must
reproduce both files or the exact refusal. The [profile checks](profiles.mjs)
record ten additional output collision tests separately.

| Area | Regression controls |
| --- | --- |
| Counter and host | Exact reviewed pairs, real two-root and three-root modules, strict TS, native and seeded histories, signed zero, guard and setter failure order, and later clicks. |
| Aliases and selections | All 52 unit aliases, reserved names, named host imports and missing, repeated, partial or unsafe selections. The legacy keyword declaration has TS1359. Shared aliases are checked against valid declarations. |
| Scanner and guards | Both pointer widths, 4,247 native histories per target, eight changing lengths and all eight checked-add and guard combinations. The 17,580-byte ordinary audit output exceeds the 2,048-byte budget. The browser build uses a separately checked compact-control module. |
| Integrated modules | Strict two-way TS checks for 115 exports of nine arithmetic, branch, generic, enum and payload inputs. Each adapter job gets only its own bindings. |
| Todo and JSON | Eight standalone roots with explicit live views, native histories and declarations. The compatibility adapter rejects nested JSON roots. The direct unit test covers all ten roots. |
| Original and revised TodoMVC | Generated authority, strict declaration compatibility, exact imports, repeat bundles and page assets. Mutations challenge signatures, selections, callback state and host policy. |
| Invalid inputs | Exit 1, exact stderr, empty stdout and neither output. Spawn errors, signals, unexpected diagnostics and partial artifacts fail the run. The closure fixture distinguishes unsupported closure arguments, missing explicit authority and the legacy closure rejection. |

## Integration and proof boundary

[Full verification](../verify.py) runs this audit after the [18-module
inventory](../verify_retirement.mjs). The [package comparison](../cli_equivalence/README.md)
then reuses these inputs with a pinned independent compiler. The [fast syntax
checks](../verify_syntax.py) exercise the default compiler separately.

The audit compiles scalar Lean dependencies, checks generated Rust bindings,
parses the counter with JsCore and regenerates its source certificate. Its
digest must match the [checked artifact](../../proof/generated/SharedLlbcCounterArtifact.lean).
Full kernel replay with CounterSpec and the thirteen negative controls
belongs to the proof build. The certificate covers two counter functions
under JsCore assumptions. The [scanner proof](../../docs/shared-scanner-proof.md)
has its own byte and stable-view assumptions. Neither certificate verifies
general CLI behavior, host implementations, TypeScript, bundles or browser
execution. The full gate retains native comparisons, Lean mutations, the
scanner budget and Chromium replays.
