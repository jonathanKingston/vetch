#!/usr/bin/env bash
# Focused extraction for the browser check. All outputs stay under target/.
set -euo pipefail
cd "$(dirname "$0")/../.."
charon=${1:?path to the pinned Charon binary}
runtime=${2:?path to the generated scalar.mjs}
[[ $("$charon" version) == *bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9* ]] || {
  echo "Use the Charon revision pinned in tools/build.sh" >&2
  exit 1
}
export RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0
cargo build --locked --manifest-path emitter/Cargo.toml --target-dir target/emitter \
  --features legacy-reference --bin llbc-emit-js --bin scalar-unit-emit --bin llbc-emit-js-legacy-reference
out=$(mktemp -d "$PWD/target/rollback.XXXXXX")
trap 'rm -rf -- "$out"' EXIT
extraction=(--preset=aeneas --sysroot=default --no-dedup-serialized-ast)
"$charon" cargo "${extraction[@]}" --dest-file="$out/counter.llbc"
"$charon" rustc "${extraction[@]}" --dest-file="$out/host.llbc" \
  -- --crate-name=counter_host --crate-type=lib --edition=2024 src/host.rs
bin=target/emitter/debug
oracle="$out/target/legacy-reference/dist"
mkdir -p "$out/dist" "$oracle"
"$bin/llbc-emit-js-legacy-reference" "$out/counter.llbc" "$oracle/counter.mjs" bindings.json
"$bin/llbc-emit-js" "$out/host.llbc" "$out/dist/host.mjs" bindings.json
"$bin/scalar-unit-emit" llbc "$out/counter.llbc" shared-llbc-counter.json "$out/dist/counter.mjs"
cp "$runtime" "$out/dist/scalar.mjs"
node tools/deploy-smoke/rollback.mjs "$out/dist" "${@:3}"
