# Browser host bindings

Use this adapter when a Rust controller needs native browser objects or
callbacks. Rust owns product logic. A declarative manifest names primitive
browser operations, local modules, and emitted Rust callback exports. The
compiler generates the JavaScript boundary; a demo does not write its own
bridge or build script.

`browser-host-bindgen` emits static modules without evaluating source text.
Opaque objects use page-local, never-reused u32 handles; zero denotes absence.
The Rust controller releases handles and explicitly stops or disconnects browser
resources. Releasing a handle alone does not stop or close anything. Promises
invoke the native operation synchronously (important for user activation) and
then call the named Rust success or error export. Event bindings support
explicit removal; an optional one-shot listener still has a handle to release.
Error objects passed to a Rust callback are handles and must be released.

This is an explicit host ABI, not blanket Web IDL coverage or a proof of Web
APIs. Browser operations, the optional local modules, and build manifests are
trusted program inputs. Do not accept an arbitrary manifest from a web page
and treat generated code as sandboxed. This first path targets emitted
JavaScript; it does not add Rust async desugaring or claim Wasm/bytecode parity.

Build the two compiler executables once:

```sh
cargo build --locked --manifest-path emitter/Cargo.toml --bin llbc-emit-js --bin browser-host-bindgen
```

Use the shared command with your pinned Charon and those binaries. For a
browser module, the build infers the LLBC imports and exports from the browser
manifest unless an explicit `--bindings` file is supplied. Either way, the
builder checks the entry point and every event, frame and promise callback
against the actual arities exported by the compiler before writing either
generated module. This checks argument counts, not the semantic types or
ordering of forwarded arguments.

```sh
python3 tools/build_demo.py path/source.rs path/app-core.mjs \
  --browser-bindings path/browser-bindings.json --browser-output path/app-host.mjs
```

The browser module must be adjacent to the generated Rust module. Add
`--check` to compare both outputs without writing either one.
