# Monomorphic LLBC byte entries

Run this from the repository root with the pinned toolchain.

```sh
bash tools/compile_crate.sh "$BUNDLE" examples/mono-bytes examples/mono-bytes/bindings.json target/mono/first.mjs
node examples/mono-bytes/check.mjs target/mono/first.mjs
```

The opt-in `monomorphic` binding names one safe public byte-slice function
with a fixed byte-array result. Charon starts at that path and specializes
trait calls. The `include` list names dependency crates whose bodies to
extract. The emitter follows concrete declaration IDs from the entry and
rejects missing bodies and unknown external calls.

This mode consumes the pinned Charon's trusted, typed, structured LLBC.
It needs concrete tuple declarations, so it omits the Aeneas preset.
It targets a small subset of Rust for byte-processing experiments. It
does not support unwinding or destructor effects. Panics stop execution.
There is no Lean correctness proof of this lowering.
