#!/usr/bin/env bash
# Reproduce the split between clean extraction and proof translation.
set -euo pipefail
bundle=$(cd -- "${1:?Pass the December 14 or December 21 upstream Aeneas bundle directory}" && pwd)
here=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
cp "$here"/{ordinary,noawait,ready,pending}.rs .
toolchain=$("$bundle/charon" toolchain-version)
test "$toolchain" = nightly-2026-11-25
case $("$bundle/charon" version) in
    "0.1.341 (f981ec142c425fd41aa6b1087112af0cb55c9409)") version=0.1.341; release=nightly-2026.12.14-b89ab1e ;;
    "0.1.343 (bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9)") version=0.1.343; release=nightly-2026.12.21-6aaefc2 ;;
    *) echo "Unexpected upstream Charon revision" >&2; exit 1 ;;
esac
test "$("$bundle/aeneas" -version)" = "aeneas $release"
for example in ordinary noawait ready pending; do
    rustup run "$toolchain" rustc --crate-type=lib --edition=2024 "$example.rs"
    "$bundle/charon" rustc --preset=aeneas --mir=optimized --sysroot=default \
        --no-dedup-serialized-ast --dest-file="$example.llbc" -- \
        --crate-type=lib --edition=2024 "$example.rs" >"$example.charon.log" 2>&1
    jq -e --arg version "$version" '.charon_version == $version and .has_errors == false' "$example.llbc" >/dev/null
    mkdir "$example-out"
    status=0
    "$bundle/aeneas" -backend lean -dest "$example-out" "$example.llbc" >"$example.aeneas.log" 2>&1 || status=$?
    if [[ $example == ordinary ]]; then
        test "$status" = 0
        printf '%s: clean extraction and Lean generation\n' "$example"
    else
        test "$status" != 0
        grep -q 'Invalid input for unop: transmute<core::ptr::non_null::NonNull<core::task::wake::Context' "$example.aeneas.log"
        printf '%s: clean extraction; Aeneas rejected the poll context conversion\n' "$example"
    fi
done
