# Rust support

Start with the [quickstart](quickstart.md). Support varies by compiler profile:
see [the roadmap](roadmap.md) and [shared-backend conformance](../emitter/SHARED-CONFORMANCE.md).

## What compiles

This describes the default profile and gives representative examples, not an
exhaustive compatibility matrix. In the default profile, exported functions take and return `u32`, `u8`, `u64`, `i32`, `f64` or `bool`
(a `u8` argument outside 0 through 255 throws `RangeError`). Checked `u8` `+`, `-`, `*`, `/` and `%` panic
like Rust. A `u64` crosses the boundary as a BigInt, as with wasm-bindgen (anything else, including a
Number, throws `RangeError`); `u64` comparisons and checked `+` and `-` work, and other `u64`
arithmetic is refused.
They can also return local records and `Result`. Inside the crate you can use:

- Boolean logic including `!`, ordering comparisons on `u8`/`u32`/`u64`/`usize`,
  `if`/`else`, `while` loops with `break` and `continue`, integer `match`,
  local enums (fieldless, or with payloads) and `Result`.
- `for` loops over `a..b` and `a..=b` on `u32`/`i32`/`usize`, their `.rev()`
  and `.step_by(n)`, arrays and slices of scalars (`for x in &arr`,
  `arr.iter()`), and `.enumerate()` of any of these.
- `usize` arithmetic. `usize` is 32-bit, as on wasm32, so it panics past
  `u32::MAX` where 64-bit native Rust would not.
- Scalar `const` items and `u32::MAX` (other std constants are refused),
  private `Option` of a scalar or a tuple of scalars (a private fn can return
  one), matched with `if let`, `_` arms and guards, and `.unwrap()`,
  `.expect()` and `.unwrap_or()` on those Options and on `Result`. Shared borrows of scalars (`&u32`).
- Checked `u32`/`i32` arithmetic, which panics like Rust. Also `%`, bitwise ops,
  shifts, selected methods such as `wrapping_add` and `checked_add`, `f64` and
  supported numeric casts.
- Local structs, `&mut` borrows of locals and fields, methods, direct calls, and
  `?` on `Result` with a local error type.
- Generic functions and traits with static dispatch (monomorphised).
- Closures, capturing or not, called directly or passed to a generic `F: Fn*`
  parameter, and `map`, `and_then`, `filter`, `is_some_and`, `is_none_or`,
  `map_or`, `unwrap_or_else` and `or_else` on a supported `Option` with a
  closure argument. Plain `is_some()`/`is_none()` on a `checked_*` result is
  refused ("only non-generic named records"); use `is_some_and` or `match`. Closures may mutate captured locals, and `&mut u32`-style
  borrows of scalar locals and fields work.

**Strings and vectors.** A crate whose functions use `String` or `Vec`, or
export a `&str` or non-byte slice parameter, is compiled with the owned
collection subset automatically (the same as `"owned_collections": true` in
`bindings.json`). Exports may then take `&str`, `&[T]`, `&Vec<T>`, records and
`Option`s of these, and return `String`, `Vec<T>` and records; JS sees
`string`, `Array` and plain objects. Inside, you can use `String::new`,
`push_str`, `+=` and `clear` on a local or field `String`, `+ &str`,
`to_string`/`to_owned`/`clone`, `==`/`!=`, `len`, `is_empty`, `contains`,
`starts_with`/`ends_with`, `replace`, `strip_prefix`/`strip_suffix`,
`split_once`, `trim`, and `Vec::new`, `push`, `pop`, `len`, indexing, `remove`
and `for x in &v` / `v.iter()`. In this subset, `chars()` and
`chars().enumerate()` iterate Unicode scalar values. A local `char` can be
compared or pushed onto a local `String`. See the [collection fixture](../tools/collections.rs)
for examples, including a private helper returning `Option<String>`.
This subset refuses trait implementations other
than enum `TryFrom`/`Clone`, `.unwrap()` on `Result`, and `&mut String`
parameters.

**Definition maps (experimental).** With `"owned_collections": true`, the
default JavaScript emitter handles standard `BTreeMap<String, u32>`
construction, `contains_key`, `len`, and `insert`. A returned map is an opaque
token scoped to its emitting module. An export can take one borrowed token;
it cannot consume one by value. Nested maps, callbacks and operations that
observe sorted order are outside this subset. Native/JavaScript comparisons
cover this path; the map operations do not yet have Lean certificates.

For [byte vectors](../examples/byte-vectors), `Vec<u8>` crosses as an ordinary
array of integers from 0 through 255. A borrowed `&[u8]` still takes a
`Uint8Array`. Run the example with the same bundle as the quickstart.

```sh
bash tools/compile_crate.sh ../aeneas-bundle examples/byte-vectors examples/byte-vectors/bindings.json out/bytes.mjs
node examples/byte-vectors/check.mjs out/bytes.mjs
```

The [RustCrypto SHA-256 example](../examples/rustcrypto-sha256) compiles
`Sha256::digest` through one structured LLBC graph. The `monomorphic`
binding selects a local entry and includes named crates for Charon to
specialize. The [trait](../examples/mono-bytes) and
[array builder](../examples/llbc-byte-builder) examples isolate these features.
To compile only a dependency function through the ordinary preset, use
`dependency_root` with `fixed_arrays` for fixed array references and block
slices.

The exported functions check their JS arguments on entry. Rust panics become a
thrown `Error("Rust panic")`, with no unwinding or `Drop`.

Some things are rejected with a message naming the function. The ones you are
most likely to hit:

| Rust | Error today | Workaround |
| --- | --- | --- |
| Iterator chains outside the supported shapes | `foreign Rust call …` and similar | `while i < n { …; i += 1 }` |
| `total += x` with `x: &u32` | `unsupported rvalue: Ref` | `total += *x` |
| An `Option` payload or operation outside the active subset | Unsupported enum or payload shape | Match explicitly or use a supported record or local enum |
| `usize` public parameters | `public inputs must be u32, i32, f64 or bool` | Pass `u32` |
| Exported `char` parameters or results | Unsupported public type | Pass or return a string |
| `format!`, `split`, or unsupported `Vec<String>` methods | `foreign Rust call …` | Build a local string, use `split_once`, or use the vector methods above |
| A `&mut String` parameter | `unsupported write place` | Return the new `String` |
| Other std methods (`unwrap_err`, …), or a named `fn` passed to `Option::map` | `foreign Rust call "NAME"`, `function pointers need a checked callback state` | `match` explicitly, or wrap the `fn` in a closure |
| Unsupported non-scalar `const` items or tuple shapes | `const items must be u8, u32, usize, i32, f64 or bool`, `only non-generic named records…` | Inline the value, use a struct |
| Closures stored or returned, `dyn Trait`, `async` | rejected | Named `fn` items for DOM callbacks |
| Enum payload fields other than `u32`, `[i32; N]` arrays, a closure taking an `i32` or capturing a `u64` | `only local fieldless #[repr(u32)] enums are supported`, `unsupported rvalue: Aggregate`, `only non-generic named records are supported`, `unsupported rvalue: Ref` | Store `u32` and cast |

Rust type and borrow errors come from `rustc` during the Charon step, as usual.
On `LLBC emission failed:`, the runtime and LLBC may already exist.
[roadmap.md](roadmap.md) tracks the full subset and what comes next.

**What you get for your own crate.** Lean proves properties of the
[scalar expression language](emission-proof.md). The quickstart checks
fixed expectations in Node. It does not run native Rust or certify the
generated module. Compare your own module with native Rust on the same inputs:
`node tools/rust_js_differential.mjs --aeneas BUNDLE --emitter target/emitter/debug/llbc-emit-js --scalar scalar.mjs --crate src/lib.rs`
does that for a single-file crate whose exports take and return scalars.
