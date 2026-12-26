# Signed and binary64 operations on shared LLBC

This is opt-in through `scalar-unit-emit llbc` with
`checked_rust_scalars`. The selected private counter kernel, production CLI,
host capabilities, storage policy and binding defaults stay unchanged.

## Source and target contract

* Only `I32` and `F64` extend the scalar types. Signed literals and float
  bit strings must be canonical and in range. Charon's binary64 bits are
  authoritative. The decimal display field has no semantic role.
* On i32, ordinary arithmetic and negation require Charon's `Panic` mode.
  Negation lowers to checked subtraction from zero. Both division and
  remainder trap on zero divisors and on `MIN, -1`. The quotient uses
  `(x - x % y) / y`. Both results normalize integer zero to +0.
  Addition, subtraction and multiplication check the bounds before
  narrowing. Every in-range product and both adjacent overflow thresholds
  are exactly representable in binary64.
* Signed bit operations work on 32-bit values. The signed right shift
  propagates the sign. Check the original count against 0 and 32 before
  applying any JavaScript shift. The pre-existing restriction on signed
  constant counts for unsigned shifts still applies. Integer match tags are
  validated at their source width and carried as typed Core literals.
* Binary64 add, subtract, multiply and negate require `Wrap`. Division and
  remainder require `UB`. These are Charon's float operation tags. The
  interpreter uses Rust f64 arithmetic and partial ordering. The backend
  builds Number operations including true unary negation. Rust equality
  uses IEEE equality. The test harness checks the observed outputs with
  SameValue, distinguishing signed zeros and treating NaNs as equal. It
  makes no claim about NaN payloads.
* Casts between i32 and u32 reinterpret the low 32 bits. Both widths widen
  exactly to f64. The existing public u32 representation admits -0 and its
  identity conversion to f64 preserves that sign. Core unsigned integers
  have a single zero. Float-to-integer casts clamp to the destination
  interval and truncate toward zero, with NaN mapping to zero. The existing
  unsigned cast paths keep their explicit pointer profiles.
* The public guards reject coercible objects. i32 rejects -0 with RangeError.
  f64 accepts all primitive Numbers including -0, infinities and NaN, and
  throws TypeError for other inputs. Both declare as TypeScript `number`.

The original emitter and `tools/signed_float.rs` do not support f32. The
shared path refuses f32. Future support needs binary32 literals, a specified
public boundary, rounding at each operation and conversion, and its own
native oracle. Other signed widths, pointer-sized conversions involving the
new types, and the `wrapping_*` and `checked_*` methods are outside this slice.

## Focused verification and integration

Use the pinned toolchain, a fresh output directory and one explicit isolated
Cargo target. Build the three binaries from the same checkout.

```sh
cargo build --locked --offline -j 1 --manifest-path emitter/Cargo.toml \
  --target-dir "$TARGET" --bin llbc-emit-js --bin scalar-unit-emit --bin scalar-unit-check
```

Each of the three existing fixture checks in `tools/verify.py` already has a
fresh Charon input, overflow-checked native executable, legacy JS and sibling
declarations. Keep the original checks and the legacy scalar dependency for
generics. Run the following additional check once per fixture, with a distinct
new output directory for each. The last argument is the pinned TypeScript
compiler script.

```sh
node tools/verify_shared_signed_float.mjs "$TARGET/debug" "$LLBC" "$NATIVE" \
  "$LEGACY_MJS" "$NEW_DIR" node_modules/typescript/bin/tsc
```

| LLBC input | Whole module | Additional differential coverage |
| --- | ---: | --- |
| `signed_float.llbc` | 30 exports | All 30, signed switch, mixed record construction and private call |
| `bit_ops.llbc` | 19 exports | Seven signed operations and shift counts |
| `generics.llbc` | 14 exports | Signed selection and pair construction |

The verifier compares Rust, Core, legacy JS and the exact generated JS.
It checks invalid arguments, error class and message, deterministic bytes,
export sets and bidirectional strict TypeScript assignability. The signed
fixture additionally pins the Rust file, JS and declaration SHA-256 values,
checks two valid source mutations, and requires exact diagnostic refusals
with neither output for 29 malformed or unsupported source variants. Any
intentional byte change needs review against the actual new artifact.

A hand-written Lean model of local arithmetic equations (`proof/LlbcSignedFloat.lean`)
was removed in the December 2026 proof cleanup because it was not tied to the Rust source, LLBC or emitted JavaScript; it is in git history. The source and byte checks are executable regressions. The shared module has no end-to-end JsCore certificate here.

For integration, include the three
replays alongside the existing fixture checks. Run the full retirement
inventory, existing source and byte certificates, native suites and browser
gates on the combined tree. The inventory tracks interface admission alone.
