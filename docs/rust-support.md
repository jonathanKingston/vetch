# Rust support

Start with the [quickstart](quickstart.md). `rustc` checks types and borrows,
then Charon extracts typed LLBC. The default `llbc-emit-js` compiler lowers
it through shared Core and prints JavaScript with Oxc. The
[crate build](../tools/compile_crate.sh) uses the shared `compact-control`
profile for both ordinary and certified output. An unsupported translation
stops the build. The legacy printer is a separate test reference.

## What compiles

Support depends on the receiver, concrete types, target and operations
reached from each export. The linked examples show tested combinations.
To limit extraction to a public function and its dependencies,
[select roots](quickstart.md#4-compile-selected-functions-optional) with
`--start-from`. The compiler still checks the library. The `export_only` binding
filters exports after extraction.

### Numbers and control flow

| Rust | JavaScript boundary and tested operations |
| --- | --- |
| [`u8`](../tools/u8_ops.rs) | Integer from 0 through 255. Checked addition, subtraction, multiplication, division, remainder, comparisons and casts. |
| [`u32` and `i32`](../tools/wrapping_checked.rs) | Integer in the corresponding range. Checked arithmetic, bitwise operations, shifts and selected wrapping and checked methods. |
| [`u64`](../tools/u64_ops.rs) | `bigint` in range. Comparisons, checked addition, subtraction and multiplication, `wrapping_mul`, XOR, casts to and from `u8` and `u32`, and `u64::from` for both smaller types. The shift count can be a `u64` or an in-range `i32` literal such as `x << 63`. A runtime count of 64 or more panics. |
| [`f64`](../tools/signed_float.rs) and `bool` | Numbers and booleans. Floating-point arithmetic, selected casts, comparisons and short-circuit logic. |
| [`usize`](../tools/iterators.rs) | Local arithmetic follows the extracted target. A 32-bit intermediate can overflow on wasm32 where the 64-bit host succeeds. Selected counts such as `text.chars().count()` can return `usize`. Use `u32` for public indices and cast locally. |

- Signed right shifts extend the sign bit. In [bit operations](../tools/bit_ops.rs),
  a negative shift count or one at least 32 panics on a 32-bit operand.
  The [signed kernel checks](../tools/certify_signed.py) also cover
  `i32::wrapping_add`, `wrapping_sub` and `wrapping_mul` on all inputs.
- [Scalar constants](../tools/const_items.rs) include `MIN`, `MAX` and `BITS`
  on `u8`, `u32` and `u64`. The [`u32` methods](../tools/ord_methods.rs)
  include `min`, `max` and `clamp`. Inverted clamp bounds panic.
- Use `if`, integer `match`, `while`, `break`, `continue` and
  [range loops](../tools/ranges.rs). Tested iterators include reversal,
  half-open `step_by`, borrowed arrays and slices, `iter` and `enumerate`.
  General adapter chains and inclusive stepped ranges remain gaps.
- [Assertions](../tools/assertions.rs) cover boolean `assert!`, literal
  messages, `unreachable!()` and `debug_assert!` when enabled by `rustc`.
  Formatted messages and `assert_eq!` need separate support.

### Records, enums and calls

- Local structs, field updates, methods, direct calls, [generic functions
  and statically dispatched traits](../tools/generics.rs) work for supported
  concrete instances. Public entry points are monomorphic.
- The [mixed scalar example](../tools/fixtures/differential/mixed_records.rs)
  combines local generic calls with private records, enums, option
  callbacks and reversed range iteration on a checked 64-bit target. Its
  `u64` values and private `usize` locals use `bigint`. Public arguments
  and results stay scalar. See the [frontend limits](../emitter/SHARED-UNITS.md#closed-procedures).
- Match [numeric enums](../tools/numeric_enum.rs) and use nested patterns
  with [payload enums](../tools/payload_enum.rs). The [`Result` examples](../tools/result_try.rs)
  propagate local errors with `?`. Private scalar [`Option` values](../tools/option_predicates.rs)
  support copies, `is_some` and `is_none`. Selected `Option` and `Result`
  values support [`unwrap`, `expect` and `unwrap_or`](../tools/unwrap.rs).
- [Closures](../tools/closures.rs) can capture and mutate locals, borrow
  fields and pass through `Fn`, `FnMut` and `FnOnce` parameters. The
  [scalar closure regression](../tools/fixtures/differential/closure_scalars.rs)
  takes an `i32` argument and captures a `u64` in separate functions. Tested
  `Option` methods include `map`, `and_then`, `filter`, `is_some_and`,
  `is_none_or`, `map_or`, `unwrap_or_else` and `or_else`. Stored closures
  and `dyn Trait` remain outside this subset. [Host callbacks](../tools/host_callbacks.rs)
  require named functions and an approved host interface.

### Text and collections

The compiler recognizes supported collection signatures automatically.
JS receives strings, arrays or plain objects for the corresponding
Rust values. An important exception is a borrowed `&[u8]`, which uses
`Uint8Array`. A `Vec<u8>` uses an ordinary array of byte values.

- [Text operations](../tools/collections.rs) include building and clearing
  strings, `push_str`, `+=`, concatenation, cloning, equality, `contains`,
  `starts_with` and `ends_with`. See [formatting](../tools/format_macro.rs)
  for plain Display placeholders and escaped braces, and [decimal parsing](../tools/str_parse.rs)
  for `u32` and `i32` with a fallback.
- For [`&mut String`](../tools/mut_string.rs), pass a writable
  `{ value: string }` object. Clearing and appending update the caller's
  `value` field. An owned clone keeps its original contents.
- `str::len` counts UTF-8 bytes. [`chars()` loops](../tools/char_loops.rs)
  iterate Unicode scalar values. A single `next()` or `next_back()` can
  return the first or last scalar as `Option<char>`, check for presence
  or choose a default. Selected [`char` predicates](../tools/verify_char_predicates.py)
  accept a JS string containing exactly one Unicode scalar. For a `char`
  argument, [`is_ascii()`](../tools/char_ascii.rs) accepts the standard
  method's immediate shared borrow, including under `!` and `&&`. Lean
  [checks the decoded scalar](../tools/fixtures/AsciiScalar.lean) for the direct
  call. A guarded `MASK & (1 << c as u128) != 0` with a local literal
  `u128` constant and a `false` non-ASCII branch uses four private `u32`
  words. Lean proves the shift and index bounds and the four-word result.
  Native comparisons cover the wrapper, dynamic array read and compositions.
  The two full `unicode-ident` predicates can also use a non-ASCII branch
  that looks up a bit in two immutable byte tables. Vetch checks both
  table definitions, the fallback index and every arithmetic bound. It
  emits checked reads through shared Core. [Lean](../tools/fixtures/BoundedByteLookup.lean)
  proves the index calculations safe under those bounds. The tests compare
  both predicates to native Rust on every Unicode scalar. This does not
  allow arbitrary `get_unchecked` calls.
  The [byte-vector example](../examples/byte-vectors/lib.rs) uses `str::as_bytes`
  and `String::as_bytes` for private UTF-8 views. The emitted `TextEncoder`
  call has differential tests and no translation certificate.
- Byte slices support [`is_empty`](../tools/byte_empty.rs) and
  [checked reads](../tools/byte_index.rs). The [composition checks](../tools/feature-compositions.md)
  cover selected `any` and `all` predicates on bytes and text byte views.
  These include `iter().copied()` before either consumer with a pure byte
  predicate and at most one supported scalar capture. They also cover
  `filter(...).count()` with byte comparisons and shifts, and both counting
  folds used by `bytecount`. `position` and `rposition` return indices in
  the original slice. On `text.as_bytes()`, comparisons with literal and
  captured bytes and checks outside the ASCII digit interval return UTF-8
  byte offsets. A matching byte can lie inside a multibyte character.
  Identity and widening maps support selected checked
  sums and collection into fresh `Vec<u8>` or `Vec<u32>` outputs. On
  wasm32, impossible reservations trap before the first element read.
- Vectors support [literal and repeat forms](../tools/vec_macro.rs), selected
  `push`, `pop`, length and indexing operations, and
  [mutable slots and reborrows](../tools/cli_equivalence/mutable_vector.rs). JS callers must
  preserve exclusive access. Do not pass a mutable array again through
  another argument, even inside a record.
- [Definition maps](../tools/text_maps.rs) support empty `BTreeMap<String, u32>`
  construction, `contains_key`, `len` and `insert`. A map crosses as an opaque
  token tied to its module. An export can borrow one token. Insertion needs
  a mutable borrow and returns the prior value as `null` or an object with
  a `value` field. Owned map inputs and sorted traversal remain unsupported.

### Safe Rust async tasks

The separate [experimental async frontend](../examples/async-proof-spike/README.md)
supports seven forms. A task can omit `await`, await a ready value, suspend
once, suspend once and request a wake, stay pending until cancellation,
await a fresh one-shot receiver, or retain a result across a second
receiver await. The task owns its receivers and their waker registrations.
The frontend generates synchronous Rust before Charon runs. Optional
Lean checks cover this model, the
emitted JavaScript and the modeled event protocol. The frontend and browser
scheduler remain outside that proof. The ordinary crate path still rejects
native coroutine LLBC. The separate [two-poll experiment](../examples/async-proof-spike/README.md#one-suspension-and-resumption)
checks a specific pending child under explicit frame and pointer assumptions.

## Common limits and verification

Exports check JS arguments on entry. Supported Rust panics throw
`Error("Rust panic")`. General unwinding and user-defined destructors
remain unsupported. The [refusal checks](../tools/verify.py) require
the expected diagnostic and absence of both emitter outputs for these cases.

| Example | Diagnostic fragment | What to use |
| --- | --- | --- |
| [`u32::rotate_left`](../tools/unsupported.rs) | `scalar Core requires local normal callees` | Use shifts and bitwise operations with explicit count handling. |
| [Closure passed to a host](../tools/closure_callback.rs) | `unapproved static-text import table or source crate` | Register an approved named callback. |
| [Public `i64` input](../tools/unsupported_match.rs) | `record/scalar frontend refuses reference or unsupported type` | Choose a supported width when it preserves the required range. |
| [Observable destructor](../tools/owned_drop.rs) | `scalar Core refuses statement/effect` | Express the operation directly where cleanup order permits. |
| [`Result::unwrap_err`](../tools/result_unwrap.rs) | `unsupported opaque call in payload unit` | Match both arms explicitly. |

Run the [byte-vector example](../examples/byte-vectors) and
[focused checks](ci.md#fast-development-feedback-and-timings) with the
pinned bundle. The syntax suite compares native Rust and JavaScript.
[Certificates](../README.md#certifying-your-exports) apply to specific
emitted modules. The [syntax roadmap](../SYNTAX-ROADMAP.md) tracks
remaining gaps.

```sh
bash tools/compile_crate.sh "$AENEAS_DIR" examples/byte-vectors examples/byte-vectors/bindings.json out/bytes.mjs
node examples/byte-vectors/check.mjs out/bytes.mjs
python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR" --case examples --case crates
python3 tools/validate.py async --aeneas-dir "$AENEAS_DIR"
```

With [`fixed_arrays`](../examples/fixed-array-copies/bindings.json),
borrowed `[u8; N]` and `[u32; N]` take dense arrays or the corresponding
`Uint8Array` or `Uint32Array`. Mutable parameters must be writable and
disjoint from every other borrow. Array copies have independent storage.
[The checks](../examples/fixed-array-copies/check.mjs) include overlapping
views, incorrect lengths and visibility of writes before a panic. This
binding requires 64-bit extraction with overflow checks enabled.

The [RustCrypto SHA-256 example](../examples/rustcrypto-sha256) compiles
`Sha256::digest` through one structured LLBC graph. The `monomorphic`
binding selects a local entry and includes named crates for Charon to
specialize. This experimental decoder accepts a safe `fn(&[u8]) -> [u8; N]`
and uses the Oxc output checks. Both byte profiles require explicit selection
and have runtime comparisons only. The [trait](../examples/mono-bytes) and
[array builder](../examples/llbc-byte-builder) examples isolate these features.
To compile only a dependency function through the ordinary preset, use
`dependency_root` with `fixed_arrays` for fixed array references and block
slices.

## Compare a single Rust file

For a self-contained library with public scalar functions at its root,
compare a native Rust build with the default compiler. The
[driver](../tools/rust_js_differential.mjs) reads the signatures Charon
extracted. It accepts `u8`, `u32`, `i32`, `u64`, `f64` and `bool`.
The following command uses the emitter built by the syntax checks above.
Replace the example path with your own file to try it.

```sh
node tools/rust_js_differential.mjs --aeneas "$AENEAS_DIR" \
  --emitter target/emitter/debug/llbc-emit-js \
  --crate tools/fixtures/differential/mixed_records.rs
```

The driver compares return values, JavaScript types and panics on 24
inputs per export by default. An unsupported root signature stops the
comparison. The [proof guide](proofs.md) describes the separate Lean checks.
