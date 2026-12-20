#!/usr/bin/env bash
# Compile a Rust library crate to a JavaScript ES module with the default emitter.
#
#   bash tools/compile_crate.sh [--certify[=require]] AENEAS_BUNDLE CRATE_DIR BINDINGS.json OUTPUT.mjs
#
# Writes OUTPUT.mjs, OUTPUT.d.mts, the LLBC it was compiled from (OUTPUT.llbc)
# and the Lean-generated scalar runtime (scalar.mjs) next to OUTPUT.mjs.
# Needs rustup, `lean` 4.36.0 on PATH (elan picks it up from lean-toolchain)
# and the pinned Aeneas release bundle, which contains Charon.
#
# --certify also runs the Lean translation-validation checker on every export
# (tools/certify_crate.py). Certified exports are served from checked modules in
# OUTPUT.certified/, the rest stay the default emitter's code and are reported
# as unverified. Unverified exports are warnings; --certify=require makes them
# errors. Needs the bundle's Lean library built (`lake build` or
# `lake exe cache get` in AENEAS_BUNDLE/backends/lean).
# See "Compile your own crate" in README.md.
set -euo pipefail

certify=
case ${1:-} in
    --certify) certify=warn; shift ;;
    --certify=warn) certify=warn; shift ;;
    --certify=require) certify=require; shift ;;
    --certify=*) echo "--certify takes warn or require" >&2; exit 2 ;;
esac
if [[ $# != 4 ]]; then
    echo "usage: $0 [--certify[=require]] AENEAS_BUNDLE CRATE_DIR BINDINGS.json OUTPUT.mjs" >&2
    exit 2
fi
app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
aeneas=$(cd -- "$1" && pwd)
crate=$(cd -- "$2" && pwd)
bindings=$(cd -- "$(dirname -- "$3")" && pwd)/$(basename -- "$3")
output_dir=$(mkdir -p -- "$(dirname -- "$4")" && cd -- "$(dirname -- "$4")" && pwd)
output="$output_dir/$(basename -- "$4")"
if [[ $output != *.mjs ]]; then
    echo "OUTPUT must end in .mjs" >&2
    exit 2
fi

# The generated module imports this exact sibling. Never replace it with itself.
case ${output##*/} in
    [sS][cC][aA][lL][aA][rR].mjs)
        echo "Choose another output name. scalar.mjs is reserved for the runtime." >&2
        exit 2 ;;
esac

toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$app/rust-toolchain.toml")
if [[ $("$aeneas/charon" toolchain-version) != "$toolchain" ]]; then
    echo "The bundle's Charon expects $("$aeneas/charon" toolchain-version), this repository pins $toolchain." >&2
    exit 1
fi

# 1. The emitter.
RUSTUP_TOOLCHAIN="$toolchain" cargo build --quiet --locked \
    --manifest-path "$app/emitter/Cargo.toml" --target-dir "$app/target/emitter"

# 2. The scalar runtime the generated module imports, emitted by the verified Lean emitter.
lean_out=$(mktemp -d)
trap 'rm -rf -- "$lean_out"' EXIT
(
    cd "$app"
    export LEAN_PATH="$lean_out${LEAN_PATH:+:$LEAN_PATH}"
    for module in ScalarEmitter LlbcCheckedAdd ScalarBranching; do
        lean --root=proof -o "$lean_out/$module.olean" "proof/$module.lean" > /dev/null
    done
    lean --run proof/ScalarEmitMain.lean > "$output_dir/scalar.mjs"
)

# 3. Rust -> LLBC with Charon. Overflow checks make Rust arithmetic panics explicit.
llbc="${output%.mjs}.llbc"
(
    cd "$crate"
    RUSTUP_TOOLCHAIN="$toolchain" CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true \
        "$aeneas/charon" cargo --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
        --dest-file="$llbc"
)

# 4. LLBC -> JavaScript and TypeScript declarations.
"$app/target/emitter/debug/llbc-emit-js" "$llbc" "$output" "$bindings"
echo "Wrote $output, ${output%.mjs}.d.mts and $output_dir/scalar.mjs"

# 5. Optional: certify each export with the Lean checker.
if [[ -n $certify ]]; then
    RUSTUP_TOOLCHAIN="$toolchain" cargo build --quiet --locked --manifest-path "$app/emitter/Cargo.toml" \
        --features backend-js/compact-control --target-dir "$app/target/compact-scanner" --bin scalar-unit-emit
    require=()
    if [[ $certify == require ]]; then require=(--require); fi
    (
        cd "$aeneas/backends/lean"
        RUSTUP_TOOLCHAIN="$toolchain" lake env python3 "$app/tools/certify_crate.py" ${require[@]+"${require[@]}"} \
            "$app" "$aeneas" "$llbc" "$bindings" "$output"
    )
fi
