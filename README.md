# Vetch

Vetch is an experimental compiler from Rust to JavaScript for the browser. It emits standard ES modules
and TypeScript declarations, so you can import the result into a JavaScript app.

[Vetch demos](https://vetch.dev/) · [Quickstart](docs/quickstart.md) · [Rust support](docs/rust-support.md) · [Syntax roadmap](SYNTAX-ROADMAP.md)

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

To limit the build to specific public functions and their dependencies,
see [selecting library functions](docs/quickstart.md#4-compile-selected-functions-optional).
Use [focused validation](docs/ci.md#fast-development-feedback-and-timings) to compare
the emitter with native Rust and rerun just the relevant Lean checks.

## Shared compiler

The default `llbc-emit-js` command, `tools/compile_crate.sh` and the counter,
scanner and TodoMVC builds use the shared Core IR and Oxc backend.
`--shared` retains the explicit adapter policy. The older printer is a
feature-gated differential reference. A failed shared compilation never
retries through it.

## Safe Rust async tasks

The [async examples](examples/async-proof-spike/README.md) cover ready futures,
pending and resumed polls, two consecutive awaits, waker replacement,
cancellation, promises, timers and fetch. Compare native Rust with both
shared profiles from the repository root using the pinned bundle.

```sh
python3 tools/verify_async.py "$AENEAS_DIR" --both-profiles --output target/async-demo
```

For a [local browser demo](examples/async-proof-spike/README.md#try-the-browser-example),
add `--demo target/async-site` and serve that directory. Cancel a timer to
see which waits and frames are dropped.

This opt-in frontend handles a closed subset. It lowers tasks to synchronous
Rust before Charon. Lean checks the lowered model against emitted JavaScript
and the modeled event protocol. General coroutine extraction and the browser
scheduler remain outside that proof.

## What is checked

[What the proofs prove](docs/proofs.md) states the exact claim a Lean certificate
makes and the assumptions behind it. [Reading the coverage report](docs/proofs.md#reading-the-coverage-report)
shows how to find the kernel evidence for a particular export.

Lean checks parts of the compiler and selected generated programs, including
counter and scanner builds. Other paths are covered by comparisons against
native Rust and by browser tests. For your own crate, `tools/compile_crate.sh
--certify` inventories all emitted exports and checks eligible crate-level
functions against the exact delivered module. See
[what the checks cover](docs/translation-validation.md).

### Certifying your exports

```sh
bash tools/compile_crate.sh --certify ../aeneas-bundle CRATE_DIR BINDINGS.json out/lib.mjs
```

The checker uses the emitted inventory. `exports` renames functions and
`export_only` selects them. Implicit exports count. For each eligible
crate-level function the checker reads the Aeneas model of the same LLBC.
Lean checks the source proof, the parse of the exact module and agreement
with its JavaScript semantics. Turning certification on preserves the
shared module and its declarations.

The command prints `certified` or `UNVERIFIED` per export with a reason and
writes `out/lib.certified/report.json`. `--certify=require` fails if any
export is unverified. Check the exit status before using a build. This mode
checks after emission, so a failed check may leave a compiled module.
Both modes need Python 3.11 or later. Model generation can fail before a
report is available.

The checker reads a small subset today, including `u32`, `bool` and byte-slice
parameters, `u32`, `bool`, `Option` and record results, `+`/`-`, comparisons,
`match`, `while` loops and calls. Most crates will see some exports
unverified. It needs the bundle's Lean library built once (`lake build` in
`../aeneas-bundle/backends/lean`, or `lake exe cache get` there first to fetch
Mathlib). The local fixture and crate commands share a Lake project in
`target/fixture-checker`. They reuse compiled checker libraries and generate
fresh certificates on each invocation.

## Reference

- [Rust support and common refusals](docs/rust-support.md)
- [Async tasks and browser examples](examples/async-proof-spike/README.md)
- [Architecture and backend conformance](emitter/SHARED-CONFORMANCE.md)
- [Benchmarks](docs/benchmarks.md) and [reproducible CI](docs/ci.md)
- [Roadmap](docs/roadmap.md)

## License

[GNU Affero General Public License v3.0 or later](LICENSE).
