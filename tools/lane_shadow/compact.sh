#!/usr/bin/env bash
# Rebuild both compact candidates from the parity lane's fresh scanner extraction.
set -euo pipefail
stage=$1
inputs="$stage/cli/inputs"
llbc="$stage/scanner.llbc"
cp "$inputs/scanner-host.llbc" "$llbc"
compact="$stage/compact"
mkdir "$compact"
cargo build --locked --manifest-path emitter/Cargo.toml --features backend-js/compact-control \
    --target-dir "$stage/compact-target" --bin scalar-unit-emit --bin scalar-unit-check
bin="$stage/compact-target/debug"
"$AENEAS_DIR/aeneas" -backend lean "$llbc" -dest "$compact" -namespace MarkdownModel
lake="$AENEAS_DIR/backends/lean/.lake"
export LEAN_PATH="$compact:$lake/build/lib/lean"
for lib in "$lake"/packages/*/.lake/build/lib/lean; do
    if [[ -d "$lib" ]]; then LEAN_PATH="$LEAN_PATH:$lib"; fi
done
lean -DwarningAsError=true --root="$compact" -o "$compact/Scanner.olean" "$compact/Scanner.lean"
for name in AeneasNominal AeneasSourceTarget AeneasBorrowedText AeneasScalar AeneasScalarMatcher \
    AeneasCalls AeneasScalarTactics ExportAeneasScalar; do
    lean -DwarningAsError=true --root=proof -o "$compact/$name.olean" "proof/$name.lean"
done
node tools/source_target_header.mjs Scanner "$llbc" "$compact/Scanner.lean" "$compact/header.json"
lean -DwarningAsError=true --run proof/RunAeneasScalar.lean Scanner MarkdownModel.scan \
    "$compact/unit.json" "$compact/Artifact.lean" unit.json --closed-calls \
    --source-target64 "$compact/header.json" "$llbc" "$compact/Scanner.lean"
node tools/compact_scanner_manifest.mjs MarkdownModel "$llbc" "$compact/Scanner.lean" "$compact/manifest.json"
"$bin/scalar-unit-emit" llbc "$llbc" scanner-scalar-unit.json "$compact/scanner-llbc.mjs"
"$bin/scalar-unit-emit" aeneas "$compact/unit.json" "$compact/manifest.json" "$compact/scanner-aeneas.mjs"
