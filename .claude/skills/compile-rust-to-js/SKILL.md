---
name: compile-rust-to-js
description: Compile a Rust library crate to a JavaScript ES module with rust-js-verified-emitter, fix code the emitter rejects, and explain what is and isn't verified. Use when asked to turn Rust into JS with this repository, or when llbc-emit-js reports "LLBC emission failed".
---

# Compile Rust to JavaScript with rust-js-verified-emitter

The tool compiles a small subset of Rust to an ES module (`.mjs`) and TypeScript
declarations (`.d.mts`). Charon turns the crate into LLBC, then the default
emitter (`llbc-emit-js`) writes JS. The README section "Compile your own crate"
is the human version of this skill.

## 1. Check the toolchain

From the repository root:

- `rustup toolchain list` must include `nightly-2026-11-25` (with `rustc-dev`,
  `rust-src`, `llvm-tools`). It must match `rust-toolchain.toml`.
- `lean --version` must report 4.36.0. With elan, run it from the repository
  root so `lean-toolchain` applies.
- An Aeneas release bundle unpacked somewhere, usually `../aeneas-bundle`.
  `../aeneas-bundle/charon toolchain-version` must print the same nightly.
  The download URL is in `README.md` and `tools/setup_ci.sh`.

If something is missing, install it with the commands in README step 1. Don't
use another nightly or Charon: the LLBC format changes between versions.

## 2. Compile

```sh
bash tools/compile_crate.sh AENEAS_BUNDLE CRATE_DIR BINDINGS.json OUT_DIR/NAME.mjs
```

This builds the emitter, writes `scalar.mjs` (the Lean-generated runtime the
module imports) next to the output, extracts LLBC with overflow checks on and
emits `NAME.mjs` and `NAME.d.mts`. It also keeps `NAME.llbc` for debugging.
Reserve `scalar.mjs` for the runtime and ship it alongside the module.

`BINDINGS.json`:

```json
{
  "exports": { "rust_fn_name": "jsExportName" },
  "imports": { "rust_extern_fn": ["./host.mjs", "jsFunction"] }
}
```

`exports` renames public functions. Use `export_only` to restrict the Rust names.
Imports are Rust functions declared in `unsafe extern "Rust" { safe fn name(...) -> ...; }`, as in
`src/host.rs`. The emitter trusts the JS import to honour the Rust signature.

A working example is `examples/quickstart` (run it with
`node examples/quickstart/check.mjs OUT.mjs` after compiling).

## 3. Write Rust the emitter accepts

Public (exported) functions take `u32`, `i32`, `f64` or `bool`. They return
those, a local struct of them, or `Result`. Inside the crate, these work:
Boolean logic including `!`, ordering comparisons on `u8`/`u32`/`usize`,
`if`/`else`, `while` with `break`/`continue`, `for` over `a..b`/`a..=b` on
`u32`/`i32`/`usize` with `.rev()`, `.step_by(n)` and `.enumerate()`, `for x in
&arr` and `arr.iter()` over arrays and slices of scalars, `usize` arithmetic
(32-bit, like wasm32), scalar `const` items, integer `match`, local structs and
enums (with or without payloads), `&mut` borrows, methods, direct calls,
checked arithmetic (panics like Rust), `%`, bitwise ops and shifts,
selected methods such as `wrapping_add` and `checked_add` (match the `Option`
or call `.unwrap()`, `.expect()` or `.unwrap_or()` on it), private
`Option` of scalars or scalar tuples and functions returning them (matched
with `if let`, `_` arms and guards),
`.unwrap()`/`.expect()`/`.unwrap_or()` on `Result`, `f64`, `Result` with
`?` and a local error type, generic functions and traits (static dispatch), and closures called directly,
passed to `F: Fn*` parameters or to `Option::map`/`and_then`/`filter`/
`is_some_and`/`is_none_or`/`map_or`/`unwrap_or_else`/`or_else`.

Rewrite these before compiling. They are rejected today:

| Instead of | Write |
| --- | --- |
| `for` over a `Vec`, or `.map()`/`.filter()`/`.zip()` and other adapters | `let mut i = 0; while i < n { …; i += 1; }` |
| `total += x` where `x: &u32` | `total += *x` |
| `Option<T>` for a record, `String` or `Vec` `T` | A local enum such as `enum Found { Yes(Item), No }` |
| Other std methods (`unwrap_err`, …) | An explicit `match` |
| `opt.map(named_fn)` | `opt.map(\|v\| named_fn(v))` |
| A non-scalar `const` (array, struct, `&str`) | The literal |
| Tuples | A named struct |
| `u8`/`u64`/`usize` parameters on exports | `u32` parameters |
| `chars()`, `char`, `format!`, `split` | The `&str` methods README.md lists under "Strings and vectors" |
| A `&mut String` parameter | Return the new `String` |
| A trait impl or `Result::unwrap` in a crate that uses `String`/`Vec` | Plain functions and an explicit `match` |
| Stored or returned closures, `dyn Trait`, `async` | Not general features yet. Say so, and don't fake them |

A crate that uses `String` or `Vec`, or exports `&str`/`&[T]` parameters, is
compiled with the owned collection subset automatically: see "Strings and
vectors" in README.md for the accepted methods.

Don't derive `Debug` or other formatting traits. Charon extracts the derived
`fmt`, and the emitter rejects it.

## 4. Read the errors

- Rust type and borrow errors come from `rustc` inside Charon. Fix them as usual.
- `LLBC emission failed: FN: MESSAGE` names the Rust function and the construct.
  The runtime and LLBC may remain after failure. Use the table above.
  Search `emitter/src/` for the message to see the exact rule.
  - `unsupported rvalue: BinaryOp` / `UnaryOp`: an operator or operand type
    outside the subset.
  - `public inputs must be u32, i32, f64 or bool`: an exported signature.
  - `foreign Rust call "NAME"`: a std or other-crate function.
  - `unsupported LLBC shape: …`: a construct the decoder doesn't model, such as
    a promoted constant like `&A`.
- At runtime, invalid `u32` inputs throw `RangeError` and invalid Booleans throw
  `TypeError`. A Rust panic throws `Error("Rust panic")`.
  There is no unwinding and `Drop` doesn't run.

## 5. Check the output and report honestly

- Test the module against native Rust on the same inputs, including
  boundaries and overflow. The quickstart checks fixed expectations only. Run
  `node_modules/typescript/bin/tsc --noEmit` on a consumer if types matter.
- When you report results, be exact about verification. Lean proves properties of
  the scalar expression language described in `EMISSION-PROOF.md`. The repository's
  counter builds and scanner carry kernel-checked certificates. **A user's own crate gets no proof
  or certificate** unless it was compiled with `compile_crate.sh --certify`, and then only
  the exports that run prints as `certified` (also in `OUTPUT.certified/report.json`).
  The emitter isn't verified in general. Don't call the output "verified" or "proved"
  beyond those certified exports. Say the rest was compiled by the default emitter and tested.
- The shared backend (`llbc-emit-js --shared`, `scalar-unit-emit`) is opt-in and
  admits a different subset (it rejects the quickstart crate, for example). Use
  the default emitter unless asked.
