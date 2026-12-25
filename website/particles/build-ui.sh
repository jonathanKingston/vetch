#!/bin/sh
set -eu
cd "$(dirname "$0")"
rustc --target wasm32-unknown-unknown --crate-type cdylib -C opt-level=z -C panic=abort -C strip=symbols ui.rs -o ui.wasm
