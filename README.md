# Vetch

Vetch is an experimental compiler from Rust to JavaScript for the browser. It emits standard ES modules
and TypeScript declarations, so you can import the result into a JavaScript app.

[Vetch demos](https://vetch.dev/) · [Quickstart](docs/quickstart.md)

[How it works](HOW-IT-WORKS.md) follows one counter click from Rust to the
generated JavaScript and explains what Lean checks.

## Compile your own crate

Run the demos to see emitted JavaScript, WebAssembly and shared bytecode side
by side where available. To build your own module, follow the
[quickstart](docs/quickstart.md) and compile the example crate, then import its
`play` function:

```js
import { play } from "./out/quickstart.mjs";

play(3, 10); // 60
```

## Browser build selection

The no-flag build selects the shared emitter for the counter only. TodoMVC
and the scanner still use the legacy emitter. Set `JS_BACKEND=default` and
rebuild with the same pinned bundle to restore the legacy counter.

## What is checked

[What the proofs prove](docs/proofs.md) explains the certificate claims,
their assumptions and [how to check which fixtures ran](docs/proofs.md#reading-the-coverage-report).

Lean checks parts of the compiler and selected generated programs, including
counter and scanner builds. Other paths are covered by comparisons against
native Rust and by browser tests. Compiling a crate does not certify its output
unless you ask: `tools/compile_crate.sh --certify` runs the Lean checker on every
export and serves the ones it certifies from checked modules (below). See [what
the checks cover](docs/translation-validation.md).

### Certifying your exports

```sh
bash tools/compile_crate.sh --certify ../aeneas-bundle CRATE_DIR BINDINGS.json out/lib.mjs
```

For each export in `BINDINGS.json`, this extracts the Aeneas model of the same
LLBC, emits the function with the compact-control emitter, and has
`proof/ValidateAeneasJsMain.lean` write a certificate that Lean's kernel then
checks. It prints one line per export, `certified` or `UNVERIFIED` with the step
that refused it, and writes `out/lib.certified/report.json`. When at least one
export is certified, `out/lib.mjs` becomes a re-export facade: certified exports
come from `out/lib.certified/NAME.mjs`, the rest from the default emitter's
module, moved to `out/lib.unverified.mjs`. Unverified exports are warnings;
`--certify=require` makes them fail the compile.

The checker reads a small subset today: `u32`, `bool` and byte-slice
parameters, `u32`, `bool`, `Option` and record results, `+`/`-`, comparisons,
`match`, `while` loops and calls. Most crates will see some exports
unverified. It needs the bundle's Lean library built once (`lake build` in
`../aeneas-bundle/backends/lean`, or `lake exe cache get` there first to fetch
Mathlib), and the first run compiles the checker into `target/certify-lean`.

## Reference

- [Rust support and common refusals](docs/rust-support.md)
- [Architecture and backend conformance](emitter/SHARED-CONFORMANCE.md)
- [Benchmarks](docs/benchmarks.md) and [reproducible CI](docs/ci.md)
- [Roadmap](docs/roadmap.md)

## License

[GNU Affero General Public License v3.0 or later](LICENSE).
