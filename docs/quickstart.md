# Compile your own crate

This takes a library crate and produces `crate.mjs`, `crate.d.mts` and the
`scalar.mjs` runtime it imports. It uses the default emitter. These setup commands are for Linux x86-64. On macOS, use the pinned Aeneas bundle
for your architecture from the [same release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.06-7d2dc39).

### 1. Install the pinned tools (once)

```sh
git clone https://github.com/jonathanKingston/vetch
cd vetch

# Rust: the nightly that Charon is built against
rustup toolchain install nightly-2026-11-25 --profile minimal \
  --component rustc-dev --component rust-src --component llvm-tools

# Lean 4.36.0 (elan reads ./lean-toolchain)
elan toolchain install leanprover/lean4:v4.36.0

# Charon and Aeneas: the pinned release bundle
mkdir -p ../aeneas-bundle
curl -L https://github.com/AeneasVerif/aeneas/releases/download/nightly-2026.12.06-7d2dc39/aeneas-linux-x86_64.tar.gz \
  | tar -xz -C ../aeneas-bundle
```

Node 20 or later runs the output. You don't need Mathlib, Chromium or `npm ci`
to compile a crate. You only need them for the full verification suite.

### 2. Compile the example

[`examples/quickstart`](../examples/quickstart) is a small crate with a record, an
enum with a payload, a `&mut self` method, a loop and `checked_add`:

```sh
bash tools/compile_crate.sh ../aeneas-bundle \
  examples/quickstart examples/quickstart/bindings.json out/quickstart.mjs
node examples/quickstart/check.mjs out/quickstart.mjs
```

Use a fresh output directory and reserve `scalar.mjs` for the runtime.
The first run builds the emitter (about a minute). After that a compile takes a
few seconds. The output looks like this:

```ts
// out/quickstart.d.mts
export function play(hits: number, value: number): number;
export function clampAdd(a: number, b: number, max: number): number;
```

```js
import { play, clampAdd } from "./out/quickstart.mjs";
play(3, 10);              // 60
clampAdd(0xffffffff, 1, 7); // 7: checked_add returned None
```

`tools/compile_crate.sh` runs four steps, which you can also run by hand:

1. `cargo build` the emitter in `emitter/`.
2. Generate `scalar.mjs` with the verified Lean scalar emitter (`proof/ScalarEmitMain.lean`).
3. Extract LLBC with `charon cargo --preset=aeneas --sysroot=default --no-dedup-serialized-ast`,
   under `RUSTUP_TOOLCHAIN=nightly-2026-11-25` with overflow checks on.
4. Emit with `target/emitter/debug/llbc-emit-js CRATE.llbc OUT.mjs bindings.json`.

### 3. Bindings

`bindings.json` names what crosses the JavaScript boundary:

```json
{
  "exports": { "play": "play", "clamp_add": "clampAdd" },
  "imports": { "format_count": ["./host.mjs", "formatCount"] }
}
```

`exports` renames public functions. Unlisted functions keep their Rust names.
Use `"export_only": ["play"]` to expose just that function. `imports` maps Rust
functions declared in an `unsafe extern "Rust" { safe fn … }` block to a module
and export. The emitter trusts imported JS to honour the Rust signature. See
[`src/host.rs`](../src/host.rs) and [`bindings.json`](../bindings.json) for a working
host import.

### Using an agent

[`.claude/skills/compile-rust-to-js/SKILL.md`](../.claude/skills/compile-rust-to-js/SKILL.md)
teaches a coding agent the same workflow: the build command, the subset, how
to rewrite rejected code and what the guarantees are. Claude Code loads it
automatically in this repository. To use it elsewhere, copy the folder to
`~/.claude/skills/`.

## Run the demos

Build first (see [ci.md](ci.md)), then serve the
repository:

```sh
npm ci
python3 -m http.server 8000 --bind 127.0.0.1
```

- [Counter](http://127.0.0.1:8000/browser/) and [its browser test](http://127.0.0.1:8000/browser/test.html).
  `src/update.rs` holds the counter. The generated `render` calls two host imports,
  implemented with `d3-format` and a DOM text update.
- [TodoMVC](http://127.0.0.1:8000/browser/todo/). The model, controller, view
  and DOM crate are Rust. `js-dom` is generated from Web IDL and follows web-sys
  names and signatures. See [todo-demo.md](todo-demo.md).
- The streaming Markdown scanner. See [scanner.md](scanner.md).

## Checks and support

The quickstart checks fixed expectations in Node. To validate your own crate,
compare the emitted JavaScript with native Rust on the same inputs. The quickstart
does not certify your compiled module; add `--certify` to `compile_crate.sh` to
have the Lean checker certify the exports it can read (see "Certifying your
exports" in the README). Neither quickstart export is in its subset yet. See [Rust support](rust-support.md) for
boundary types and common refusals, and [ci.md](ci.md) for full verification.
