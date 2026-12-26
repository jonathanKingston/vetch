#!/usr/bin/env bash
# Scanner-only subset of tools/build.sh. Called in a fresh directory by scanner_shadow.py.
set -euo pipefail
app=$PWD
staged=$1
aeneas=${AENEAS_DIR:?}
unset PYTHONOPTIMIZE PYTHONPATH
export RUSTUP_TOOLCHAIN=nightly-2026-11-25
mkdir "$staged/dist"
cargo build --locked --manifest-path emitter/Cargo.toml --target-dir "$app/target/emitter"
"$aeneas/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast --dest-file="$staged/scanner.llbc" \
    -- --crate-name=scanner --crate-type=lib --edition=2024 -C overflow-checks=on src/scanner.rs
"$app/target/emitter/debug/llbc-emit-js" "$staged/scanner.llbc" "$staged/scanner.mjs" scanner-bindings.json
mv "$staged/scanner.mjs" "$staged/dist/"
"$aeneas/aeneas" -backend lean "$staged/scanner.llbc" -dest "$staged" -namespace MarkdownModel
# The Studio bundle retains compiled packages but no Lake project metadata.
lake="$aeneas/backends/lean/.lake"
export LEAN_PATH="$staged:$lake/build/lib/lean"
for lib in "$lake"/packages/*/.lake/build/lib/lean; do
    if [[ -d "$lib" ]]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
lean -DwarningAsError=true --root="$staged" -o "$staged/Scanner.olean" "$staged/Scanner.lean"
for name in ScannerBounds JsLoops ScannerJs ScannerSpec ScannerValidation; do
    lean -DwarningAsError=true --root="$app/proof" -o "$staged/$name.olean" "$app/proof/$name.lean"
done
bash "$app/tools/cli_equivalence/historical_scanner.sh" "$staged" "$staged/audit"
