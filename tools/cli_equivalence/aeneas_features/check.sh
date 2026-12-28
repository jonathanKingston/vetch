#!/usr/bin/env bash
# Focused rehearsal for a 64-bit development host with the pinned tools installed.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo "usage: bash tools/cli_equivalence/aeneas_features/check.sh BUNDLE NEW_DIRECTORY" >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
mkdir "$2"
out=$(cd "$2" && pwd)
cd "$(dirname "$0")/../../.."
# The exporter may run inside a fresh evidence directory outside the checkout.
ELAN_TOOLCHAIN=$(cat lean-toolchain)
export ELAN_TOOLCHAIN
toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
if [[ $("$bundle/charon" toolchain-version) != "$toolchain" ||
      $("$bundle/charon" version) != *bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9* ||
      $("$bundle/aeneas" -version) != "aeneas nightly-2026.12.21-6aaefc2" ||
      $(cat "$bundle/backends/lean/lean-toolchain") != "$(cat lean-toolchain)" ]]; then
    echo "The bundle does not match the pinned Charon/Aeneas/Lean versions." >&2
    exit 1
fi
export RUSTUP_TOOLCHAIN="$toolchain" CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
export LEAN_NUM_THREADS=1 TMPDIR="$out/tmp"
stage="$out/stage"
mkdir "$TMPDIR" "$stage"
bash tools/cli_equivalence/archive_oracle.sh "$out/reference"
cargo build --locked --offline -j1 --manifest-path "$out/reference/emitter/Cargo.toml" \
    --target-dir "$out/target-reference" --bin llbc-emit-js
cargo build --locked --offline -j1 --manifest-path emitter/Cargo.toml \
    --target-dir "$out/target" --bin scalar-unit-emit --bin scalar-unit-check

# Keep the fresh exporter ahead of the bundle's Lean library. Only the
# dependency closure needed by this corpus is built in this focused run.
# Lake resolves its own Git packages. Keep caller-supplied archive settings local.
deps=$(
    unset GIT_DIR GIT_WORK_TREE GIT_INDEX_FILE GIT_ALTERNATE_OBJECT_DIRECTORIES
    cd "$bundle/backends/lean"
    lake env printenv LEAN_PATH
)
export LEAN_PATH="$stage:$deps"
for name in ScalarEmitter LlbcCheckedAdd ScalarBranching AeneasNominal AeneasSourceTarget \
        AeneasBorrowedText TextParse AeneasDecimal AeneasTextMap AeneasFormat AeneasParse \
        AeneasWrappingNeg AeneasCheckedNeg AeneasMutString AeneasScalar AeneasPrivateDecoders AeneasVectorRemove \
        AeneasVectorAppend AeneasFrontRemoval AeneasEncoding AeneasScalarMatcher \
        AeneasCalls AeneasLoopState AeneasLoopResult AeneasFunctionalLoops \
        AeneasScalarTactics ExportAeneasScalar; do
    if [[ $name == AeneasScalarMatcher ]]; then
        node tools/aeneas_matcher_checks.mjs "$stage" "$PWD"
        continue
    fi
    opts=(-j1 -DwarningAsError=true)
    case "$name" in
        AeneasPrivateDecoders|AeneasVectorRemove|AeneasVectorAppend|AeneasFrontRemoval|AeneasFunctionalLoops)
            opts+=(-M4096 -DElab.async=false) ;;
    esac
    lean "${opts[@]}" --root=proof -o "$stage/$name.olean" "proof/$name.lean"
done
lean -j1 -DwarningAsError=true --run proof/ScalarEmitMain.lean > "$stage/scalar.mjs"
checks=tools/cli_equivalence/aeneas_features
node "$checks/run.mjs" "$bundle" "$stage" "$out/target/debug/scalar-unit-emit" \
    "$out/target-reference/debug/llbc-emit-js" "$stage/scalar.mjs" "$out/replay"
node "$checks/controls.mjs" "$stage" "$out/replay" "$out/controls"
