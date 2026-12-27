#!/usr/bin/env bash
# Executed only inside the retirement verification environment. Keep the
# frozen scanner proof and mutations independent of the current JsCore gate.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: bash tools/cli_equivalence/historical_scanner.sh AENEAS_BUNDLE NEW_DIRECTORY' >&2
    exit 2
fi
aeneas=$(cd "$1" && pwd)
mkdir "$2"
audit=$(cd "$2" && pwd)
cd "$(dirname "$0")/../.."
oracle="$audit/reference"
bash tools/cli_equivalence/archive_oracle.sh "$oracle"
mkdir -p "$audit/proof/generated" "$audit/dist"
(
    cd "$oracle"
    cargo build --locked --offline -j 1 --manifest-path emitter/Cargo.toml \
        --target-dir "$audit/target-reference" --bin llbc-emit-js
    "$aeneas/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$audit/scanner.llbc" -- \
        --crate-name=scanner --crate-type=lib --edition=2024 -C overflow-checks=on src/scanner.rs
    "$audit/target-reference/debug/llbc-emit-js" "$audit/scanner.llbc" \
        "$audit/dist/scanner.mjs" scanner-bindings.json
)
# The frozen validator runs only on old-emitter output. The current JsCore
# proof separately certifies the current scanner's exact bytes.
driver="$oracle/proof/ValidateScannerMain.lean"
certificate="$audit/proof/generated/ScannerArtifact.lean"
lean -DwarningAsError=true --run "$driver" "$audit/dist/scanner.mjs" "$certificate"
cmp "$oracle/proof/generated/ScannerArtifact.lean" "$certificate"
lean -DwarningAsError=true --root="$audit/proof/generated" "$certificate"
# Use the current shared failure classifier for the historical cases.
PYTHONPATH="$PWD/tools" python3 -B "$oracle/tools/test_scanner_validation.py" "$audit/dist/scanner.mjs" "$driver"
