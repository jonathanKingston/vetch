#!/usr/bin/env bash
# Reproduce the boundary tested by this spike with the Vetch-pinned bundle.
set -euo pipefail
bundle=$(cd -- "${1:?Pass the Vetch-pinned Aeneas bundle directory}" && pwd)
here=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
cp "$here"/*.rs .
toolchain=$("$bundle/charon" toolchain-version)
for example in ordinary noawait suspended explicit; do
    rustup run "$toolchain" rustc --crate-type=lib --edition=2024 "$example.rs"
    "$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
       --dest-file="$example.llbc" -- --crate-type=lib --edition=2024 "$example.rs" >"$example.charon.log" 2>&1
    mkdir "$example-out"
    status=0
    "$bundle/aeneas" -backend lean -dest "$example-out" "$example.llbc" >"$example.aeneas.log" 2>&1 || status=$?
    case "$example" in
      noawait|suspended)
        jq -e '.has_errors == true' "$example.llbc" >/dev/null
        test "$status" != 0
        grep -Fq 'Coroutines are only supported with `--mir elaborated|optimized`' "$example.charon.log"
        grep -F "Could not translate type decl '$example::" "$example.aeneas.log" | grep -Fq '::{async} because of previous error'
        printf '%s: native rustc passed; Charon output partial; Aeneas rejected\n' "$example"
        ;;
      *)
        jq -e '.has_errors == false' "$example.llbc" >/dev/null
        test "$status" = 0
        printf '%s: native rustc, Charon and Aeneas passed\n' "$example"
        ;;
    esac
done
rustup run "$toolchain" rustc --edition=2024 --test native.rs -o native-check
./native-check
