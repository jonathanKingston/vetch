# Production CLI and package comparison

This is a separate, opt-in companion to [the #213 inventory](../verify_retirement.mjs).
The ordinary command is still `llbc-emit-js INPUT.llbc OUTPUT.mjs BINDINGS.json`.
It takes three positional paths. Production profiles, renames and selection
live in the JSON. The independent `scalar-unit-emit llbc` command uses an
explicit roots manifest followed by the output path and optional host flags.

## Run locally

Use a native 64-bit checkout with the project's pinned Rust, wasm32 target,
Charon bundle, Lean and Node. Have the locked Cargo caches, the Git commit in
`tools/fixtures/original-todo-revision` and the dependencies from
`npm ci --include=dev` available. Run from the repository root. Supply an
isolated Cargo directory and a new output directory, with its parent present.

```sh
node --test tools/cli_parity/checks.test.mjs
bash tools/cli_parity/run.sh "$AENEAS_DIR" "$ISOLATED_TARGET" "$NEW_RUN"
```

The second command includes the fast tests. It builds offline with one Cargo job,
extracts both real targets and both browser workspaces, regenerates checked
runtime inputs and writes `$NEW_RUN/audit/report.json` only after all checks
pass. No package is published. The command also produces a self-contained
counter site under `audit/site` and separate original and revised TodoMVC
`dist` directories for each CLI. `audit/{original,revised}/site` holds each
unmodified TodoMVC page with the bundled application and locked CSS assets.
The harness uses fresh scratch files only. Nothing is installed in project
`dist`, passed to a browser or published.

## Try the adapter

The two production inputs share one bindings file. The opt-in command checks
its complete symbol inventory across the pair. Use a new output directory.

```sh
mkdir "$NEW_RUN/pair"
"$NEW_RUN/bin/llbc-emit-js" --shared \
  "$NEW_RUN/inputs/counter.llbc" "$NEW_RUN/pair/counter.mjs" bindings.json \
  --with "$NEW_RUN/inputs/host.llbc" "$NEW_RUN/pair/host.mjs" \
  --host-bindings counter-host-bindings.json
```

For a single module omit `--with` and provide only the applicable bindings.
For example, the counter alone uses `{"exports":{"update_count":"update"}}`.
The host requires explicit reviewed authority. The production import table
alone cannot authorize a host call. The adapter delegates declaration and
signature checks to the existing static-text resolver and requires every
configured capability to be used. It accepts one hosted unit per invocation.

Only public, unambiguous crate-level normal functions are eligible. A
single-module `export_only` list uses Rust names before renaming. Unknown,
duplicate, empty, private or excluded selections and unused renames fail.
Selecting a subset retains the shared compiler's reachable-dependency scope.
The adapter does not audit all unselected bodies.
A callable `then` export is unsafe for dynamic import and is refused.
The adapter builds the entire requested set before opening files. It requires
new `.mjs` and `.d.mts` paths and removes its own files on ordinary write
errors. Publication across multiple files has no crash-atomicity guarantee.
The old CLI retains its original write behavior.

## Opt in to canonical output

The additional `--canonical-output` flag goes immediately after the bindings
path. It accepts the shared backend's local names, formatting and embedded
arithmetic in place of the requested legacy output form. Plain `--shared`
continues to reject non-default profiles. Neither command retries compilation
under another policy. The default three-path CLI has no new flags.

```sh
emit="$NEW_RUN/bin/llbc-emit-js"
i="$NEW_RUN/inputs"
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

The DOM example emits the module pair. The staged application also needs the
generated adapter, entry point and, for the revised application, Web IDL module.
[dom.mjs](dom.mjs) checks the dependency closure and recreates both bundles.

| Request | Canonical contract |
| --- | --- |
| `readable_locals`, `compact_locals` | Each combination selects the same ordinary shared output. This adapter has no compact backend. |
| `checked_add_only` | A single complete unhosted module. Check the closed Core operation subset in [shared_profiles.rs](../../emitter/src/shared_profiles.rs). Only checked u32 addition is allowed as arithmetic. Reject partial selection, private normal functions and other operations. No scalar helper import is needed. |
| `scalar_core_root` | Require one selected public 64-bit scalar root and check it with the existing scalar frontend. Compile the entire selection as one unit. The mutable counter remains a separate real root. Hybrid source spelling and bytes remain unavailable. |
| Scalar signatures | Plain shared admission covers u32, bool, byte slices, unit and supported record layouts. Canonical admission also allows i32 and f64. Both keep the public u8/usize refusal. |
| `--owned-payloads` | Require `owned_collections` and an unhosted single module. Use the unit's own codecs and declarations. The payload backend's keyword binding refusal remains in force. |
| `--host-bindings POLICY --wire-views --external-views` | Require `owned_collections` and one module. For unhosted live views require exactly the empty imports and signatures table. For hosts require one of the two reviewed Lean-generated table byte digests. The request must agree on imports, signatures, callback state, selection and export names. The existing resolver checks actual LLBC signatures. |

Both external tables are explicit inputs. The digest pins identify authority
only. No source, output or workload name selects a policy. Changes to either
generated table require independent review before updating the pins. The
revised authority includes two unused capabilities. Comparing the complete
table preserves those entries without synthesizing calls. Static text imports
still use the separate, byte-checked counter policy.

## Interpreting a run

At the integrated base `e7c0a080`, the original 221 commands produced
76 output sets and 145 refusals. The expanded matrix has 389 commands,
148 emissions and 241 required refusals. The original output sets remain
byte-identical. Ten opt-in diagnostics changed for recognized profile keys,
explicit authority and usage. The totals count commands across all three
entry points, including intentionally unsupported inputs.

[profiles.mjs](profiles.mjs) adds canonical invocations and compares JS
and declarations to the direct unit reference. All 228 adapter commands
also run with an empty PATH in a standalone Rust executable linked against
the same Cargo libraries without the legacy CLI or printer. It must reproduce
both files or the exact refusal. The ten output collision controls are
reported separately from semantic rejections.

| Input or option | Required observation |
| --- | --- |
| Counter and npm host | Exact reviewed pairs, real two-root and three-root modules, strict TS, native and seeded comparisons, signed zero, guard and setter failure order, and later clicks in Node. |
| Aliases and selections | All 52 unit aliases, genuine mutable wrapper, reserved names on the production adapter and named host imports. The legacy keyword declarations produce TS1359. Compare the new aliases with valid unrenamed declarations. Refuse missing, repeated, partial, unsafe and excluded bindings. |
| Scanner and guard order | Both pointer widths, exact scanner hashes, 4,247 native histories per target and eight changing lengths. Check the real runtime imports and all eight combinations on checked addition and guards. The 17,580-byte shared scanner exceeds the 2,048-byte budget. Never stage this diagnostic as a production replacement. |
| Integrated modules | Check all 115 exports of nine arithmetic, branch, generic, enum and payload inputs against the existing #213 inventory and strict bidirectional TS. Project only relevant bindings for single-module calls. The common counter mappings remain invalid on unrelated modules. |
| Standalone Todo and JSON | Eight public standalone roots with explicit live views, native histories and exact declarations. Nested JSON roots lack public ancestry evidence. Keep the adapter refusal and the independent explicit ten-root unit test. |
| Original and revised TodoMVC | Generated authority, declaration equality to direct output, strict two-way TS against legacy, exact file sets, imports, repeatable bundles and page assets. Test altered policies, selections, callback state and LLBC host signatures. Other named callback and typed Option hosts remain blocked. |
| Invalid inputs | Require exit 1, exact stderr, empty stdout and neither output. Spawn errors, signals, resource failures, unexpected diagnostics or partial artifacts fail the run. Check existing JS and declaration paths and a repeated destination across a pair. |

## Integration and proof boundary

The integrated [verification driver](../verify.py) already invokes this
directory's script after the #213 inventory and explicit unit checks.
Keep the paired CLI source changes, [isolated build](isolate.mjs) and
tests together. No common inventory or CI edits are needed. Review changed
diagnostics or hashes against fresh sources and retain the independent
legacy references.

The audit compiles the scalar Lean dependencies, compares generated Rust
bindings, parses the emitted counter with JsCore and regenerates the complete
#217 source certificate. It checks its SHA-256 against the kernel-checked
round-one artifact. This establishes reproducibility of those bytes. The
full kernel replay with CounterSpec and the thirteen negative controls still
belong to the pinned proof build. That certificate covers the two counter
exports under JsCore assumptions. It gives no general proof of the adapter,
host, TS declarations, scanner, bundles or browser execution. Matching the
[scanner bytes](../../docs/shared-scanner-proof.md) connects this run to the prior
restricted dispatch proof for stable byte views. The harness does not replay
that proof. The standalone Todo and payload behavioral limits in their own
gates still apply.

Before any production decision, retain the complete pinned Linux workflow,
native and Core comparisons, Lean proofs and mutations, scanner size budget,
and actual Chromium and matched-browser gates for the counter and both apps.
