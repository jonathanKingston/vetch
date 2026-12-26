# Checked live arguments for LLBC payloads

Use `llbc_emit_js::compilation::payloads::compile_live(input, manifest)`
to request repeated observations of tagged arguments. Call `emit()` and
`declarations()` on the same returned `LiveUnit`. The Rust example
`live_payload_check` is a test driver. The existing
[owned API and command](shared-payloads.md) retain single capture.
The production command and bindings are unchanged. The flagless
`scalar-unit-emit llbc` command selects this route when the scalar admission
refuses an unhosted module whose selected roots use local payload enums, tuples
or `Result`. `tools/verify_shared_payloads.mjs` requires its bytes to equal
this driver's for every module, root and mutation it checks. A module both
routes refuse still reports the scalar refusal.

## Which observations matter

These results use the unchanged production emitter at `3769bd9c`. The
first five examples use the retained `payload_enum` extraction.

| Input or effect | Reference | Live | Owned |
| --- | ---: | ---: | ---: |
| Circle radius getter yields 1, 2, 3, 4 in order | 8 | 8 | 2 |
| Reading the second radius changes the first from 7 to 10 and returns 2 | 12 | 12 | 9 |
| Both arguments reference the same increasing radius | 15 | 15 | 3 |
| The second tag read changes Circle to Empty | 0 | 0 | 14 |
| The second radius read throws a token after the first returns 7 | same token | same token | 14 |
| Forwarding to a private callee with an increasing field | 4 | 4 | 1 |
| Forwarding to another selected export with the same getter | 7 | 7 | 1 |

* Public entry checks arguments left to right. A tagged value requires
  a non-null, non-array object, an own tag, declared own fields, the
  selected layout and the schema's enumerable string key count.
  The guard reads a u32 field separately for each of the three reference
  tests. Each captured value must itself be a u32. A boolean is read once.
  A child is validated recursively at this point.
* The guard passes the original identity to the private kernel. A match
  reads its discriminant once, then compares the checked ordinal.
  An arm authorizes projections from that place. A later projection starts
  again at the place, so a parent getter can return a different child.
  A bound scalar or shared loan keeps the value observed when bound.
  Passing an object twice validates both occurrences in order.
* After evaluating call arguments, an internal call to a selected export
  performs the callee's public checks again on live inputs. The export
  set must agree with the reference's `export_only` selection. Visibility
  alone cannot determine this behavior.
* Every used tag, numeric field and boolean is checked at its actual
  read before comparison, arithmetic or branching. A freshly obtained
  child must be a non-array object. Further checks apply to the projections
  actually used. There is no speculative traversal, additional descriptor
  query or tag reread. A full structural invariant between reads would
  require a stronger caller contract. For example, a post-guard replacement
  child could have unrelated extra fields or supply a type-correct field
  through its prototype. Detecting that change by enumerating the child
  would itself be observable. Inputs are expected to maintain the declared
  structure. The checks assume ordinary realm intrinsics.
* A throwing access propagates the original value and preserves prior
  caller writes. Invalid values can deliberately fail earlier. For example,
  an object on the second radius read can trigger conversion in the
  reference's lower-bound comparison. Live emission raises
  `TypeError("Invalid Rust value")` without conversion. A newly invalid
  tag also fails before a wildcard arm. Malformed inputs have separate
  refusal tests and are excluded from the parity counts.

## Implementation and limits

The [frontend](../emitter/src/compilation/payloads/live.rs) preserves owned
source validation, declarations and export signatures. It specializes the
same checked LLBC flow for reachable functions with borrowed arguments.
Private Core `WireRecord` parameters carry nominal identities across edges,
loans and calls. A tuple can group them privately. Explicit Core host
operations select a tag, read a field, group a tuple or recheck a forwarded
argument. Their contracts include the operation index, layout and role so
equal-typed fields cannot be interchanged by changing just the binding.
The [backend](../crates/backend-js/src/payloads/live.rs) validates the private
signatures and roles and binds them to module-local AST functions. It
lowers every checked body before omitting unreachable owned witnesses.
No additional JS imports or external host bindings are needed.

The source subset and owned output rules still apply. Returning a borrowed
identity or placing it inside an owned sum is refused. In the direct-return
mutation of `reshape`, the reference returns the caller's object. Changing
the result radius to 14 changes the input from 7 to 14. Owned emission
leaves the input at 7. Supporting this legacy result requires an explicit
aliasing contract for outputs. A helper that needs mixed owned and borrowed record parameters
can fail exact signature validation. The specialization assumes one live
signature per source function. Generated Result packers with live inputs
are outside this path. Root selection and any wider ABI authority remain
integration decisions. Reject on error without retrying another emitter.

## Focused reproduction

Use the toolchain, native binaries, retained LLBC and legacy modules from
[the payload checks](shared-payloads.md#focused-reproduction). Set
`BUILD` to an isolated Cargo target directory, `INPUTS` to the saved
extractions, `NATIVE` to the native binary directory and `LEGACY` to the
reference output directory. Set `OLD` to the unmodified `3769bd9c`
emitter executable. Use fresh output paths for each invocation.

```sh
set -eu
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
scratch=$(mktemp -d)
cargo build --locked --offline -j 1 --manifest-path emitter/Cargo.toml \
  --target-dir "$BUILD" --bin scalar-unit-emit --example payload_check --example live_payload_check
LLBC_LIVE_PAYLOAD="$INPUTS/payload_enum.llbc" cargo test --locked --offline -j 1 \
  --manifest-path emitter/Cargo.toml --target-dir "$BUILD" --lib \
  compilation::payloads::live::tests -- --ignored --test-threads=1
owned="$BUILD/debug/examples/payload_check"
live="$BUILD/debug/examples/live_payload_check"
LIVE_PAYLOAD_CHECK="$live" node tools/verify_shared_payloads.mjs \
  "$owned" "$INPUTS" "$NATIVE" "$LEGACY" "$scratch/replay" "$TSC" \
  "$BUILD/debug/scalar-unit-emit" tools/shared_payload_bytes.json
repo=$PWD
(cd "$scratch" && "$CHARON" rustc --preset=aeneas --sysroot=default \
  --no-dedup-serialized-ast "--dest-file=$scratch/forward.llbc" -- \
  --crate-name=forward_payload --crate-type=lib --edition=2024 -C overflow-checks=on \
  "$repo/tools/observable_views/forward_payload.rs")
node tools/observable_views/forward_payload.mjs "$scratch/forward.llbc" \
  "$OLD" "$LEGACY/scalar.mjs" "$owned" "$live" "$TSC" "$scratch/forward"
lean -j1 -M2048 -DElab.async=false -DwarningAsError=true --root=proof proof/LlbcLivePayloads.lean
```

For a fresh extraction omit the final pinned receipt argument. The
additive mode retains the owned receipt and writes `live-receipt.json`
and `live-observations.json`. The [separate saved byte checks](../tools/observable_views/live_payload_bytes.json)
cover the changed live module and two source mutations. Reversing the
two Rect projections changes the trace from `wwwhhhwh` to `wwwhhhhw`
and the result from 3 to 19. A direct move into the return slot is
accepted by the owned codec and refused by the live entry.
To inspect the reference result identity, compile
`$scratch/replay/escaping.llbc` with the unchanged reference and the
original bindings. Compare `reshape(x) === x` for
`x = { $tag: "Circle", _0: 7 }` with the emitted `replay/escaping.mjs`.

The retained run checks 18 exports, 2,323 native comparisons including
184 panics, 42 malformed source mutations and three additional controls.
Live JS joins the native, owned Core, owned JS and legacy comparisons.
The private Core tests use a separate scripted host. Declaration bytes
match the owned declarations checked against legacy under strict TS.
The payload replay includes 11 directed schedules, 106 proxy histories,
2,225 injected failures and 45 invalid inputs. The forwarding fixture
adds 45 failure points across the two selections and six exception values
per selection. The retained live payload JS is 58,376 bytes, compared
with 49,366 owned and 7,617 reference bytes before runtime imports.
The checks establish distinct reproducible byte sequences. Compactness
and timing remain separate integration gates.
Keep the [standalone Todo and JSON replay](llbc-observable-views.md)
and browser TodoMVC gates separate.

[Lean](../proof/LlbcLivePayloads.lean) proves equations for abstract stateful
reads, including stronger pure tests on admitted values, short circuiting
after an invalid second read, forwarding across a selected entry, and
fresh or throwing child projections. It evaluates the Circle, cross-argument
and two forwarding schedules. The model assumes the specified reads and
their state transitions. It does not establish LLBC translation, proxy
semantics, Core host correspondence, generated bytes or browser behavior.
