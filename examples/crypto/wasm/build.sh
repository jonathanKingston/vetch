#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p ../out
for name in portable rustcrypto; do
    cargo build --lib --locked --release --target wasm32-unknown-unknown --features "$name"
    cp target/wasm32-unknown-unknown/release/fixture.wasm "../out/$name.wasm"
done
