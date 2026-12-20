#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
rustc +stable --edition=2021 --target wasm32-unknown-unknown --crate-type=cdylib \
  -C opt-level=z -C panic=abort -C strip=symbols source/relay.rs -o relay.wasm
