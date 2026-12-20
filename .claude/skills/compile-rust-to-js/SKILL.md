---
name: compile-rust-to-js
description: Compile a Rust library crate to a JavaScript ES module with Vetch, fix code the emitter rejects, and explain what is and isn't verified. Use when asked to turn Rust into JS with this repository, or when llbc-emit-js reports "LLBC emission failed".
---

# Compile Rust to JavaScript with Vetch

Vetch compiles a subset of Rust to a JavaScript ES module (`.mjs`) and
TypeScript declarations (`.d.mts`). Charon extracts LLBC. This workflow uses
the default emitter (`llbc-emit-js`). Check the revision you are running.
Confirm support on the checked-out default emitter before relying on
features described in an open PR, an opt-in profile or a checker fixture.

## 1. Check the toolchain

Run from the [Vetch checkout](https://github.com/jonathanKingston/vetch).
Use the nightly in `rust-toolchain.toml` and Lean in `lean-toolchain`.
Check the active versions and installed components.

```sh
rustup show active-toolchain                 # nightly-2026-11-25
rustup component list --installed            # rustc-dev, rust-src, llvm-tools
lean --version                               # 4.36.0
node --version                               # 24 (repository CI pin: 24.22.1)
../aeneas-bundle/charon toolchain-version     # nightly-2026-11-25
```

Follow the [quickstart setup](../../../QUICKSTART.md) if tools are missing.
Use the [pinned Aeneas release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.06-7d2dc39).
Choose the archive for the host, e.g. `aeneas-macos-aarch64.tar.gz` for
Apple Silicon. The download in `tools/setup_ci.sh` targets Linux x86-64.
Adjust the bundle path below if needed. Charon's LLBC format is version-specific.

Before generating certificates on a PR, run the
[certificate preflight](../../../CI.md#certificate-preflight) from the
repository root. Stop on a mismatch and report the expected and actual
inputs. Keep the intended target and lockfiles intact, even on a cache miss.

## 2. Compile

Try the bundled example in a checkout with no existing `out/` directory.

```sh
bash tools/compile_crate.sh ../aeneas-bundle \
  examples/quickstart examples/quickstart/bindings.json out/quickstart.mjs
node examples/quickstart/check.mjs out/quickstart.mjs
```

For another library, replace the last three arguments with its crate directory,
bindings file and output path ending in `.mjs`. Use a fresh directory per
attempt so a failed build cannot leave you testing an older module.

The script builds the emitter, writes the Lean-generated `scalar.mjs`
runtime next to the output, extracts LLBC with overflow checks on and
emits the module and its `.d.mts` file. It keeps the `.llbc` for debugging.
Reserve `scalar.mjs` for the runtime and ship it alongside the module.

For a crate with one host import, the bindings file might look like this.

```json
{
  "exports": { "rust_fn_name": "jsExportName" },
  "imports": { "rust_extern_fn": ["./host.mjs", "jsFunction"] }
}
```

`exports` renames public functions. Other public functions keep their Rust
names. Add `"export_only": ["rust_fn_name"]` to restrict exports by Rust name.
For the example above, declare the import in the crate, e.g.
`unsafe extern "Rust" { safe fn rust_extern_fn(n: u32) -> u32; }`.
Relative imports resolve from the emitted module, so put `host.mjs` next
to it and export `jsFunction`. Host code must honour the Rust signature.
See `src/host.rs` for another example.

## 3. Write Rust the emitter accepts

Export monomorphic wrappers. Common arguments are `u8`, `u32`, `u64`, `i32`,
`f64` and `bool`. An exported `u8` takes a JS integer from 0 through 255.
A `u64` crosses as a JS BigInt; see Rust support for its arithmetic limits.
Returns can also include unit, local records and supported `Result`
types. Read the generated `.d.mts` for the exact JS shapes and test them.

- `&[u8]` takes a `Uint8Array`. A byte slice alone does not turn on owned
  collections. This is different from an owned `Vec<u8>` or a public `u8` scalar.
  The default emitter also accepts supported `Vec<u8>` and byte-option
  exports; check the generated declaration for the exact boundary.
- Functions using `String` or `Vec`, or public inputs such as `&str` or
  `&[u32]`, can switch the crate to the owned collection subset automatically.
  `&str` takes a well-formed JS string. `&[u32]` takes a plain array of u32
  numbers, so validate a narrower byte range separately if required.
- In that subset, some `Option` inputs work. For example,
  `Option<Vec<u32>>` takes `null` or `{ value: [1, 2] }`. This does not
  generalize to arbitrary payloads or to the scalar-only profile.
- Use `for x in &v` or `v.iter()` for a supported vector and dereference
  scalar elements. For text, `for c in s.chars()` iterates Unicode scalars.
  You can compare a local `char` or push it onto a local `String`.
  `s.len()` counts UTF-8 bytes. See [Rust support](../../../RUST-SUPPORT.md)
  for other tested string and vector operations.

Supported constructs include Boolean logic with `!`, ordering
comparisons on `u8`/`u32`/`usize`,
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

A directly called non-capturing closure can compile. Test captures and
combinators separately. A generic helper that needs unwind cleanup can
still fail even when its type arguments are known.

Use these fallbacks only if the specific construct is rejected. Keep
working collection and `Option` signatures intact.

| If rejected | Try |
| --- | --- |
| Consuming `for x in v` on a vector, or iterator `.map()`/`.filter()`/`.zip()` | `let mut i = 0; while i < n { …; i += 1; }` |
| `total += x` where `x: &u32` | `total += *x` |
| An `Option<T>` payload or operation outside the active subset | A local enum such as `enum Found { Yes(Item), No }` |
| Other std methods (`unwrap_err`, …) | An explicit `match` |
| `opt.map(named_fn)` | `opt.map(\|v\| named_fn(v))` |
| A non-scalar `const` (array, struct, `&str`) | The literal |
| A tuple return on an export | A named struct |
| `usize` parameters on exports | Use `u32` only if the range fits. Check narrower bounds, or redesign the boundary. |
| Exported `char`, `format!`, `split` | Use `&str` input, local `String` building or `split_once` where appropriate. |
| A `&mut String` parameter | Return the new `String` |
| An unsupported trait impl or `Result::unwrap` in the owned subset | Plain functions and an explicit `match` |
| Unsupported captures, `dyn Trait`, `async` | Use direct calls or static dispatch where possible. Report unsupported behavior. |

Don't derive `Debug` or other formatting traits. Charon extracts the derived
`fmt`, and the emitter rejects it.

## 4. Read the errors

- Rust type and borrow errors come from `rustc` inside Charon. Fix them as usual.
- `LLBC emission failed:` often names the Rust function and the construct.
  The runtime and LLBC may remain after failure. Use the table above.
  Search `emitter/src/` for the message to see the exact rule.
  - `unsupported rvalue: BinaryOp` / `UnaryOp`: an operator or operand type
    outside the subset.
  - `public inputs must be u32, i32, f64 or bool`: check the exported type
    against the active subset. Older diagnostics may not list every supported type.
  - `foreign Rust call "NAME"`: a std or other-crate function.
  - `const item initializer must be a local function`: if the expression uses
    `u32::MAX`, try a local `const LIMIT: u32 = 0xffff_ffff;` and use `LIMIT`
    instead. Recompile and compare the boundary cases with native Rust.
  - `unsupported LLBC shape: …`: a construct the decoder doesn't model, such as
    a promoted constant like `&A`.
- Scalar `u32` range failures throw `RangeError` and invalid Booleans throw
  `TypeError`. Collection guards can throw `TypeError` even for an invalid
  numeric element. A modeled Rust panic throws `Error("Rust panic")`.
  There is no unwinding and `Drop` doesn't run.

## 5. Check the output and report honestly

The quickstart checks fixed expectations only. Compare with native Rust
on the same inputs with overflow checks on. Account for 32-bit `usize`
when the native target is 64-bit. Exercise invalid JS inputs separately.

For a declaration check after the quickstart, install the locked dev
dependencies and pass a consumer file to the installed TypeScript CLI.

```sh
npm ci --ignore-scripts --no-audit --no-fund
echo 'import { play } from "./quickstart.mjs"; const n: number = play(3, 10);' > out/check.mts
node_modules/.bin/tsc --strict --noEmit --module nodenext out/check.mts
```

A plain compile produces no certificate. To ask Lean to check the generated
exports, run `compile_crate.sh --certify`. Read the per-export decisions in
`OUTPUT.certified/report.json`; only the exports marked certified were checked.
Use `--certify=require` when every export needs a certificate, and discard the
outputs of any failed invocation. The compiler and arbitrary emitted code are
not generally verified. Report which exports were certified and which were
only tested.

The shared backend (`llbc-emit-js --shared`, `scalar-unit-emit`) is opt-in and
admits a different subset. Use the default emitter unless asked otherwise.
