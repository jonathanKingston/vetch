#!/usr/bin/env bash
# Build an opt-in executable with no legacy driver or runtime discovery.
set -euo pipefail
if [[ $# != 2 && ( $# != 3 || ${3:-} != --audit ) ]]; then
    echo 'usage: bash tools/cli_equivalence/build.sh ISOLATED_TARGET NEW_BUILD [--audit]' >&2
    exit 2
fi
mkdir -p "$1"
target=$(cd "$1" && pwd)
mkdir "$2"
work=$(cd "$2" && pwd)
cd "$(dirname "$0")/../.."
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS=1 CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
for mode in baseline dispatch control; do
    options=(--lib)
    if [[ $mode != baseline ]]; then options+=(--features "backend-js/compact-$mode"); fi
    if [[ ${3:-} == --audit ]]; then
        options+=(--bin scalar-unit-emit)
        if [[ $mode == baseline ]]; then options+=(--features legacy-reference --bin llbc-emit-js-legacy-reference --bin llbc-emit-js --bin webidl-dom-bindgen); fi
    fi
    cargo build --offline --locked -j 1 --manifest-path emitter/Cargo.toml --target-dir "$target" \
        "${options[@]}" --message-format=json-render-diagnostics > "$work/$mode.jsonl"
    if [[ ${3:-} != --audit ]]; then continue; fi
    if [[ $mode == baseline ]]; then
        node tools/cli_parity/isolate.mjs "$work/$mode.jsonl" "$work/strict"
    else
        mkdir "$work/$mode"
        cp "$target/debug/scalar-unit-emit" "$work/$mode/scalar-unit-emit"
    fi
done
node tools/cli_equivalence/link.mjs "$work/package" "$work/baseline.jsonl" "$work/dispatch.jsonl" "$work/control.jsonl"
echo "Opt-in executable: $work/package/llbc-emit-js-shared"
