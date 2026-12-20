#!/usr/bin/env bash
# Produce independent, fresh inputs for the CLI comparison. No common build required.
set -euo pipefail
cd "$(dirname "$0")/../.."
if [[ $# != 2 ]]; then
    echo "usage: bash tools/cli_parity/prepare.sh BUNDLE NEW_INPUTS" >&2
    exit 2
fi
charon=$(cd "$1" && pwd)/charon
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS=1
[[ $("$charon" toolchain-version) == "$RUSTUP_TOOLCHAIN" ]]
[[ $("$charon" version) == *e24d723784bbaf54f33165d3b50ef1fe056de168* ]]
mkdir "$2"
inputs=$(cd "$2" && pwd)
flags=(--preset=aeneas --sysroot=default --no-dedup-serialized-ast)
"$charon" cargo "${flags[@]}" --dest-file="$inputs/counter.llbc" -- \
    --offline --locked --target-dir "$inputs/counter-target"
extract() {
    local name=$1 crate=$2 file=$3
    shift 3
    "$charon" rustc "${flags[@]}" --dest-file="$inputs/$name.llbc" -- \
        --crate-type=lib --crate-name="$crate" --edition=2024 --out-dir="$inputs" "$@" "$file"
}
extract host counter_host src/host.rs
for name in typed_host host_callbacks closure_callback guard_order record_value_fixture todo_json_fixture checked_add \
    signed_float bit_ops wrapping_checked generics branching numeric_enum payload_enum result_try try_from_enum; do
    extract "$name" "$name" "tools/$name.rs" -C overflow-checks=on
done
extract todo todo src/todo.rs -C overflow-checks=on
extract scalar-fixture scalar_core_fixture emitter/tests/scalar_core_fixture.rs -C overflow-checks=on
for profile in host wasm32; do
    target=()
    if [[ $profile == wasm32 ]]; then target=(--target=wasm32-unknown-unknown); fi
    extract "scanner-$profile" scanner src/scanner.rs -C overflow-checks=on "${target[@]}"
    extract "unsigned-$profile" llbc_unsigned_fixture tools/llbc_unsigned_fixture.rs -C overflow-checks=on "${target[@]}"
    extract "index-$profile" byte_index tools/byte_index.rs -C overflow-checks=on "${target[@]}"
done

rustc --edition=2021 tools/native.rs -o "$inputs/counter-native"
rustc --edition=2024 -C overflow-checks=on tools/guard_order_native.rs -o "$inputs/guard-order-native"
rustc --edition=2024 -C overflow-checks=on tools/scanner_native.rs -o "$inputs/scanner-native"
rustc --edition=2024 -C overflow-checks=on tools/todo_native.rs -o "$inputs/todo-native"
export LEAN_PATH="$inputs${LEAN_PATH:+:$LEAN_PATH}"
for name in ScalarEmitter LlbcCheckedAdd ScalarBranching JsCore JsCoreParse; do
    lean -j1 -DwarningAsError=true --root=proof -o "$inputs/$name.olean" "proof/$name.lean"
done
lean -j1 -DwarningAsError=true --run proof/ScalarEmitMain.lean > "$inputs/scalar.mjs"
lean -j1 -DwarningAsError=true --run proof/ScalarEmitMain.lean --add-only > "$inputs/scalar-add.mjs"
lean -j1 -DwarningAsError=true --run proof/ScalarEmitMain.lean --rust > "$inputs/scalar_bindings.rs"
cmp emitter/src/scalar_bindings.rs "$inputs/scalar_bindings.rs"

# The revised and pinned original browser workspaces have only local crates.
# No Rust code, host table, entry or installed npm asset is rewritten here.
export CARGO_NET_OFFLINE=true LEAN_NUM_THREADS=1
revised="$inputs/revised"
mkdir "$revised" "$revised/dist"
(
    cd browser-rust
    export CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true
    "$charon" cargo --merge-crates --merged-crate-name todomvc "${flags[@]}" \
        --dest-file="$revised/todo-dom.llbc" -- --locked --workspace --target-dir "$revised/target"
)
for name in BrowserPlatform BrowserWire BrowserGuards TodoSnapshot BrowserJson; do
    lean -j1 -DwarningAsError=true --root=proof -o "$inputs/$name.olean" "proof/$name.lean"
done
lean -j1 -DwarningAsError=true --run proof/BrowserBoundary.lean bindings > "$revised/dom-bindings.json"
lean -j1 -DwarningAsError=true --run proof/BrowserBoundary.lean js > "$revised/dist/dom-checked.mjs"
lean -j1 -DwarningAsError=true --run proof/BrowserBoundary.lean entry > "$revised/dist/todo-entry.mjs"
bash tools/stage_original_todo.sh "$PWD" "$(dirname "$charon")" "$inputs/original"
