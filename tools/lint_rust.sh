#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

clippy_flags=(
    -D warnings
    -D clippy::dbg_macro
    -D clippy::todo
    -D clippy::unimplemented
    -D clippy::undocumented_unsafe_blocks
    -D unsafe_op_in_unsafe_fn
)

for manifest in Cargo.toml emitter/Cargo.toml browser-rust/Cargo.toml crates/js-tooling/Cargo.toml crates/core-ir/Cargo.toml crates/backend-js/Cargo.toml tools/crate-parity/Cargo.toml examples/quickstart/Cargo.toml examples/byte-vectors/Cargo.toml examples/fetch-dom/Cargo.toml examples/canvas-dom/Cargo.toml examples/console-dom/Cargo.toml examples/dataset-dom/Cargo.toml examples/events-dom/Cargo.toml; do
    cargo fmt --manifest-path "$manifest" --all --check
    features=()
    if [[ $manifest == emitter/Cargo.toml ]]; then features+=(--features legacy-reference); fi
    cargo clippy --manifest-path "$manifest" --locked --workspace --all-targets "${features[@]}" \
        --target-dir "$PWD/target/lint" -- "${clippy_flags[@]}"
done

# Each optional control-flow policy must also pass the strict backend lints.
for profile in compact-dispatch compact-control; do
    cargo clippy --manifest-path crates/backend-js/Cargo.toml --locked --all-targets \
        --features "$profile" --target-dir "$PWD/target/lint" -- "${clippy_flags[@]}"
done

# These entry points are compiled separately by Charon.
standalone=(src/host.rs src/scanner.rs)
rustfmt --edition 2024 --check "${standalone[@]}"
lint_out=$(mktemp -d)
trap 'rm -rf -- "$lint_out"' EXIT
for source in "${standalone[@]}"; do
    clippy-driver --edition=2024 --crate-type=lib --emit=metadata --out-dir "$lint_out" \
        "$source" "${clippy_flags[@]}"
done
