# Standalone collection roots

The opt-in LLBC route emits the eight public functions of `src/todo.rs` together.
The independent extraction of `tools/todo_json_fixture.rs` adds `encode` and
`decode`. It includes the Rust JSON implementation from TodoMVC. Neither
extraction exercises browser callbacks, browser storage, bundling or the DOM.

## Admission and handoff

Use the original public function names in declaration order, an export for each
root and the `checked_rust_scalars` manifest boundary. Supply
`--host-bindings empty.json --wire-views --external-views` where the entire host
table is `{"imports":{},"host_signatures":{}}`. The test driver creates the exact
manifests. No imported functions are needed. `new_model` on its own still uses
ordinary scalar admission. The unprivileged combined model and JSON manifests
still refuse respectively with `storage plan refuses public or returned references`
and `unsupported storage-plan builtin`.

* The mutable path checks both the body and its private call graph. A title
  replacement borrows the indexed row once and writes an owned string through
  that identity. Empty trimmed input follows the private removal schedule.
  Dispatch checks both fieldless conversions, each arm's arguments, its
  private callees, the destination fields and the cleanup order. An earlier
  append survives a later overflow or throwing setter.
* The shared projections reuse the loop witnesses for live data. They stage
  field observations in source order, then check and detach owned values.
  Repeated references become separate copied rows in the output.
* The guarded wire handoff reuses the readonly parameter and its nominal
  identity. It is confined to the first instruction of a single-block external
  root. The receiver checker accounts for scalar copies and the two vector
  loans. Length and index remain distinct observations. The string fold uses
  the existing move, reborrow and unwind checks. The decoder evaluates the
  private optional record once and returns the public nullable wrapper.
* Standalone integer guards check each fresh observation. Live vector
  captures, length tests, append counters and standalone wire fields are
  checked before use. A getter that becomes ill-typed can therefore fail
  where the legacy emitter coerced a value or leaked it in an owned result.
  The imported wire route remains separate. See the [observation
  schedules](llbc-observable-views.md) for the scope and differential replay.

## Focused replay

Run from the repository root. Set `SOURCES` to the round-1 saved `sources`
directory, `SCALAR_RUNTIME` to an existing checked `scalar.mjs`, `TSC` to
the TypeScript executable and `BUILD_PARENT` to an available build directory.
Use the pinned Rust toolchain, dependencies and Lean 4.36.0.

```sh
set -eu
stage=$(mktemp -d "$BUILD_PARENT/standalone-XXXXXXXX")
target="$stage/target"
export CARGO_BUILD_JOBS=1 CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
cargo build --manifest-path emitter/Cargo.toml --locked -j 1 --target-dir "$target" \
  --bin llbc-emit-js --bin scalar-unit-emit
rustc --edition=2024 -C overflow-checks=on tools/todo_native.rs -o "$stage/native"
cp "$SCALAR_RUNTIME" "$stage/scalar.mjs"
for name in todo todo_json_fixture
do
  "$target/debug/llbc-emit-js" "$SOURCES/$name.llbc" "$stage/$name.mjs" todo-bindings.json
  node tools/llbc_standalone.mjs "$target/debug/scalar-unit-emit" \
    "$SOURCES/$name.llbc" "$stage/$name.mjs" "$stage/native" "$TSC" --saved
done
LLBC_STANDALONE="$SOURCES/todo.llbc" LLBC_STANDALONE_JSON="$SOURCES/todo_json_fixture.llbc" \
  cargo test --manifest-path emitter/Cargo.toml --locked -j 1 --target-dir "$target" \
    --test llbc_standalone -- --ignored --test-threads=1
```

For a fresh extraction use the two inputs from `verify_todo` in
`tools/verify.py`, generate a corresponding reference module for **each**
input and omit `--saved`. Both modes compare repeated emission byte for byte
and check declarations in both directions. Saved mode also pins the Rust
sources, the two original LLBC files and the exact JS and declaration hashes.
The eight-export projection from the JSON source must match the model bytes.
Review any hash change against the generated modules before updating pins.
The legacy executable supplies a differential oracle only.

The main integration should run the fresh driver alongside
`tools/llbc_public_collections.mjs`, include both explicitly ignored interpreter
tests with their extraction paths. Keep all existing native profiles, add-only negative controls, browser
and production gates. This branch leaves those entry points unchanged.

## Evidence boundary

A hand-written Lean model of abstract effect schedules
(`proof/LlbcStandaloneCollections.lean`) was removed in the December 2026 proof cleanup because it was not tied to the Rust source, LLBC or emitted JavaScript; it is in git history. Native and Core execution, strict
TypeScript, refusal tests and byte comparisons are separate executable checks.
There is no browser or end-to-end artifact certificate here.
