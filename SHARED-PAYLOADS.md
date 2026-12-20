# Host-free LLBC payloads

The opt-in Rust entry is `llbc_emit_js::compilation::payloads::compile(input, manifest)`.
It uses the normal LLBC envelope and root/export manifest with
`checked_rust_scalars`. Selecting this API explicitly authorizes its owned value
ABI. The matching experimental unit command is
`scalar-unit-emit llbc INPUT MANIFEST.json OUTPUT.mjs --owned-payloads`.
It only selects public crate-level roots, requires fresh output paths
and cannot be combined with host bindings, external views or Aeneas.
Neither command tries this path after another admission fails. The
production printer and the ordinary scalar admission stay unchanged. The
flagless `scalar-unit-emit llbc` command selects the separate live entry,
not this owned one, for unhosted payload modules the scalar admission refuses. Keep the returned unit together with its codecs.
Use `emit()` and `declarations()` before writing either output. The example
`payload_check` also accepts newline-delimited JSON pairs of export name and
argument array on stdin for Core observations.

For callers that observe repeated reads of tagged inputs, see the separate
[checked live entry and its differential tests](LLBC-LIVE-PAYLOADS.md).
The owned contract and command below remain unchanged.

## What failed on the base

At `7354248f`, the ordinary unit driver stopped while scanning the statements
of `shape` and `reshape`. The tuple in `pair` triggered the builtin record
refusal. `checked_sub` reached `ResultExport(FunctionId(0))`. `recover`
failed on projections. The first `?` in `span` reached a generic call to
`Try::branch`. The two conversions called local trait methods outside the
normal free-function filter. Those diagnostics remain on the ordinary scalar
admission; the flagless command now completes these modules through the
[live entry](LLBC-LIVE-PAYLOADS.md).

## Representation and limits

* Local, acyclic monomorphic Rust products and enums use nominal immutable
  records. A sum has one optional record per variant in declaration order.
  A constructor fills exactly one slot. Even a unit variant owns an empty
  product. Only the selected Core edge receives that product. Rust default
  logical discriminants must be canonical isize indices. Niche encoding in
  memory is irrelevant here. Explicit fieldless u32 tags go through the
  existing numeric layout and switch checks.
* Matches split the live environment, carrying downcasts by full place path.
  Moves invalidate that place and prevent reuse of a partly moved parent.
  Shared loans only observe immutable values and cannot escape. Checked u32
  addition, subtraction and comparisons use the existing Core operations.
  The supported call graph is acyclic. Loops, assignments through projections,
  mutable loans, explicit destructors and observable unwind actions are refused.
  Accepted unwind paths retire inert locals and resume. Literal panics require
  the shared formatting and promotion witness.
* Standard Result uses the shared nominal schema, private Core Result and
  MatchResult. Its public adapter and nested construction use a typed Core
  helper to pack the selected payload into one of two optional slots.
  Result inputs, arbitrary nested projections and unit-valued public fields
  are outside this ABI. No change to Core's private Result export or record
  field refusals is required.
* A validated `Try::branch` preserves the two Core lanes. Only Break introduces
  a residual of source type `Result<!, E>`, represented by E. FromResidual
  validates its concrete From witness and uses either reflexivity or a
  checked local call on the error edge. TryFrom accepts the existing
  `u32` to fieldless `repr(u32)` domain with unit error. It calls the real
  body, including rejection effects and remapped discriminants.
* The public inputs are checked u32, bool and owned tagged data. Outputs are
  fresh products, `{ $tag, ...fields }` or single-key `{ ok }` / `{ err }`
  values. Structural inputs require non-array objects, own fields and the
  expected enumerable key count. Each checked property is captured once
  in schema order. Mutable proxies, repeated getter observations and live
  object identity are outside this owned-data contract. The legacy guard
  can reread properties. Review this distinction before enabling public
  dispatch. Tests cover frozen alias reuse and exception order on first reads.
  The [observation replay](LLBC-OBSERVABLE-VIEWS.md) records exact differences
  for changing getters, repeated arguments and cross-argument mutation.
* The subset is deliberately conservative. Among other restrictions, local
  trait implementations must be checked conversions, names use a restricted
  identifier vocabulary, and selected functions, layouts and control-flow
  expansion have budgets. The exact Charon version, trusted compiler metadata
  and well-formed Rust input remain assumptions.

## Focused reproduction

Use the pinned Rust, Charon and Lean 4.36 tools, the existing checked scalar
runtime and a separate legacy oracle directory. Set `BUILD` to a new isolated
target directory, `CHARON` to the bundled executable, and `TSC` to the installed
TypeScript compiler. The legacy directory contains the three
`NAME.old.mjs` and `NAME.old.d.mts` pairs and `scalar.mjs` from the audit.
The new compiler never reads them.

```sh
set -eu
repo=$PWD
scratch=$(mktemp -d)
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
cargo build -j 1 --locked --offline --manifest-path emitter/Cargo.toml \
  --target-dir "$BUILD" --example payload_check --bin scalar-unit-emit
for name in payload_enum result_try try_from_enum; do
  rustc --edition=2024 -C overflow-checks=on "tools/${name}_native.rs" \
    -o "$scratch/$name-native"
done
rustc --edition=2024 -C overflow-checks=on --test tools/try_from_enum.rs -o "$scratch/test"
"$scratch/test" --test-threads 1
for name in payload_enum result_try try_from_enum result_unwrap owned_drop; do
  (cd "$scratch" && "$CHARON" rustc --preset=aeneas --sysroot=default \
    --no-dedup-serialized-ast "--dest-file=$scratch/$name.llbc" -- \
    "--crate-name=$name" --crate-type=lib --edition=2024 -C overflow-checks=on \
    "$repo/tools/$name.rs")
done
node tools/verify_shared_payloads.mjs "$BUILD/debug/examples/payload_check" \
  "$scratch" "$scratch" "$LEGACY" "$scratch/fresh" "$TSC" "$BUILD/debug/scalar-unit-emit"
lean -j1 -M2048 -DElab.async=false -DwarningAsError=true proof/SharedPayloads.lean
```

For the exact retained audit inputs use the archived LLBC directory as the
second driver-script argument and append `tools/shared_payload_bytes.json`
as the final argument. Every recorded digest and count must match. Fresh
LLBC contains the absolute source path and target information, so keep its
new receipt separately. Repeat extraction in a fresh directory with
`--target=wasm32-unknown-unknown` after the Charon separator to exercise
32-bit source metadata. Compare the resulting modules and declarations with
the retained run using `cmp`. The native reference runs on the host throughout.

| Original fixture | Exports | Four-way cases | Panics | Malformed LLBC |
| --- | ---: | ---: | ---: | ---: |
| payload_enum | 8 | 561 | 35 | 21 |
| result_try | 8 | 1,500 | 148 | 14 |
| try_from_enum | 2 | 262 | 1 | 7 |

The focused run compares native Rust, Core, legacy JS and Oxc, repeats emission,
checks individual roots, runs the original public guards, compares declarations
in both directions under strict TypeScript and requires three well-typed
mutations to change behavior and bytes. The original unwrap and explicit
destructor controls and a nested root with unknown ancestor visibility are
three additional refusals. The unit CLI must match every successful pair and
every diagnostic. An independent collision control checks cleanup without
overwriting a pre-existing file. A timeout, signal, missing
binary or resource failure fails the check.

[The Lean model](proof/SharedPayloads.lean) proves selection of the constructed
variant, field order, rejection of wrong tags, Result packing, conversion panic
propagation and control equations for question mark and remapped conversions.
It assumes validated schemas, immutable values and typed edges. The byte
receipt is executable evidence. There is no end-to-end theorem connecting
these modules to Rust, the LLBC decoder, the JS printer or a browser.

## Integration

Review the module exports in `emitter/src/compilation.rs` and
`crates/backend-js/src/lib.rs` and the crate visibility of the scalar switch
planner separately. The example is an explicit test caller. Common dispatch
must choose a checked domain before lowering and propagate any refusal.
Retain the negative gates, byte evidence, existing native and legacy oracles,
browser tests, compact-output checks and kernel requirements. Run the full
pinned Linux workflow on the combined tree before changing production policy.
