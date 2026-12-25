#!/usr/bin/env bash
# Reproduce the split between clean extraction and proof translation.
set -euo pipefail
bundle=$(cd -- "${1:?Pass the exact December 14 upstream Aeneas bundle directory}" && pwd)
here=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
cp "$here"/{ordinary,noawait,ready,pending}.rs .
toolchain=$("$bundle/charon" toolchain-version)
for example in ordinary noawait ready pending; do
    rustup run "$toolchain" rustc --crate-type=lib --edition=2024 "$example.rs"
    "$bundle/charon" rustc --preset=aeneas --mir=optimized --sysroot=default \
        --no-dedup-serialized-ast --dest-file="$example.llbc" -- \
        --crate-type=lib --edition=2024 "$example.rs" >"$example.charon.log" 2>&1
    jq -e '.charon_version == "0.1.341" and .has_errors == false' "$example.llbc" >/dev/null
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
