#!/usr/bin/env bash
# Usage: bash examples/crypto/compile.sh /path/to/aeneas-bundle
set -euo pipefail
bundle=$(cd "${1:?pass the Aeneas bundle directory}" && pwd)
cd "$(dirname "$0")"
export CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
bash ../../tools/compile_crate.sh "$bundle" portable bindings.json out/portable.mjs
bash ../../tools/compile_crate.sh "$bundle" ../rustcrypto-sha256 ../rustcrypto-sha256/hybrid.json out/direct.mjs
node ../rustcrypto-sha256/check-digest.mjs out/direct.mjs --hybrid
bash ../../tools/compile_crate.sh "$bundle" ../rustcrypto-sha256 ../rustcrypto-sha256/digest.json out/llbc.mjs
node ../rustcrypto-sha256/check-llbc.mjs out/llbc.mjs
node ../rustcrypto-sha256/check-digest.mjs out/llbc.mjs
lean --run Words.lean out
mkdir -p out/mutant
modules=(portable.mjs scalar.mjs direct.mjs direct.blocks.mjs llbc.mjs)
for name in "${modules[@]}"; do
    for file in "${modules[@]}"; do cp "out/$file" out/mutant/; done
    printf ' ' >> "out/mutant/$name"
    if lean --run Words.lean out/mutant >out/mutation.log 2>&1; then
        echo "accepted a changed $name" >&2
        exit 1
    fi
    grep -Fq "emitted bytes changed in $name" out/mutation.log
    echo "Correctly rejected a one-byte change to $name"
done
bash wasm/build.sh
cargo build --locked --release --features rustcrypto --bin native --manifest-path wasm/Cargo.toml
node_modules/.bin/wasm2js out/rustcrypto.wasm -O3 --enable-bulk-memory --enable-sign-ext -o out/rustcrypto.mjs
node prepare.mjs
