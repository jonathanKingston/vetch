#!/usr/bin/env bash
# Compile a Rust library crate to a JavaScript ES module with the default emitter.
#
#   bash tools/compile_crate.sh [--certify[=require]] AENEAS_BUNDLE CRATE_DIR BINDINGS.json OUTPUT.mjs
#
# Writes OUTPUT.mjs, OUTPUT.d.mts, the LLBC it was compiled from (OUTPUT.llbc)
# and the Lean-generated scalar runtime (scalar.mjs) next to OUTPUT.mjs.
# With byte_wrapper, the LLBC and kernel are OUTPUT.blocks.{llbc,mjs,d.mts}
# and the entry IR is OUTPUT.ll.
# Needs Node 20+, rustup, `lean` 4.36.0 on PATH (elan picks it up from lean-toolchain)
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
# Keep ordinary builds on the LLBC-only path. The optional wrapper gets
# a separate sibling for the LLBC kernel and a private rustc IR input.
selection=$(node -e '
    const config = JSON.parse(require("fs").readFileSync(process.argv[1]));
    if ("monomorphic" in config) {
        const {entry, include} = config.monomorphic;
        const ident = s => typeof s === "string" && /^[a-zA-Z_]\w*$/.test(s);
        if (Object.keys(config).length !== 1 || typeof entry !== "string" ||
            !entry.includes("::") || !entry.split("::").every(ident) ||
            !Array.isArray(include) || !include.every(ident))
            throw Error("invalid monomorphic LLBC selection");
        process.stdout.write("mono:" + [entry, ...include].join(","));
        process.exit(0);
    }
    const root = config.dependency_root ?? "";
    if (root !== "" && (typeof root !== "string" || !/^[a-zA-Z_]\w*(::[a-zA-Z_]\w*)+$/.test(root)))
        throw Error("expected a dependency path");
    if (config.byte_wrapper && (!root || !config.fixed_arrays))
        throw Error("byte_wrapper needs a dependency root and fixed arrays");
    process.stdout.write((config.byte_wrapper ? "wrapper" : "llbc") + ":" + root);' "$bindings")
root=${selection#*:}
kernel=$output
if [[ $selection == wrapper:* ]]; then
    # Stage both modules. A rejected wrapper must not replace an older kernel.
    wrapper="$lean_out/${output##*/}"
    kernel="${wrapper%.mjs}.blocks.mjs"
fi
llbc="${kernel%.mjs}.llbc"
(
    cd "$crate"
    # An opt-in root limits Charon to one dependency call graph. Ordinary
    # builds still start at the local crate.
    set -- --dest-file="$llbc"
    if [[ $selection == mono:* ]]; then
        # Charon monomorphization needs concrete tuple declarations, which
        # are incompatible with the Aeneas preset's synthetic tuple type.
        IFS=, read -r -a paths <<< "$root"
        set -- "$@" --monomorphize --start-from "${paths[0]}" \
            --reconstruct-fallible-operations --reconstruct-asserts \
            --reconstruct-matches --reconstruct-panic-calls --inline-anon-consts
        for dep in "${paths[@]:1}"; do set -- "$@" --include "$dep"; done
    else
        set -- "$@" --preset=aeneas
        if [[ -n $root ]]; then
            set -- "$@" --start-from "$root" --include "${root%%::*}"
        fi
    fi
    RUSTUP_TOOLCHAIN="$toolchain" CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true \
        "$aeneas/charon" cargo --sysroot=default --no-dedup-serialized-ast \
        "$@"
)

# 4. LLBC -> JavaScript and TypeScript declarations.
"$app/target/emitter/debug/llbc-emit-js" "$llbc" "$kernel" "$bindings"
if [[ $selection == wrapper:* ]]; then
    ir="$lean_out/wrapper.ll"
    (cd "$crate" && RUSTUP_TOOLCHAIN="$toolchain" cargo rustc --locked --release --lib -- \
        --emit="llvm-ir=$ir" -Cno-vectorize-loops -Cno-vectorize-slp \
        -Csymbol-mangling-version=v0 -Ccodegen-units=1)
    node "$app/tools/byte_wrapper.mjs" "$ir" "$bindings" "$kernel" "$wrapper"
    cp "$kernel" "${kernel%.mjs}.d.mts" "$llbc" "$wrapper" "${wrapper%.mjs}.d.mts" "$output_dir/"
    cp "$ir" "${output%.mjs}.ll"
    echo "Linked ${output%.mjs}.blocks.mjs"
fi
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
