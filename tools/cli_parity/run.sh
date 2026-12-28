#!/usr/bin/env bash
set -euo pipefail
if [[ $# != 3 ]]; then
    echo "usage: bash tools/cli_parity/run.sh BUNDLE ISOLATED_CARGO_TARGET NEW_RUN" >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
mkdir -p "$2"
target=$(cd "$2" && pwd)
mkdir "$3"
work=$(cd "$3" && pwd)
cd "$(dirname "$0")/../.."
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS=1 CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0
node --test tools/cli_parity/checks.test.mjs
cargo build --locked --offline -j 1 --manifest-path emitter/Cargo.toml --target-dir "$target" \
    --features legacy-reference --bin llbc-emit-js-legacy-reference \
    --bin llbc-emit-js --bin scalar-unit-emit --bin webidl-dom-bindgen \
    --message-format=json-render-diagnostics > "$work/build.jsonl"
node tools/cli_parity/isolate.mjs "$work/build.jsonl" "$work/bin"
bash tools/cli_parity/prepare.sh "$bundle" "$work/inputs"
node tools/cli_parity/verify.mjs "$work/inputs" "$work/bin" "$work/audit"
echo "CLI and package audit report at $work/audit/report.json"
