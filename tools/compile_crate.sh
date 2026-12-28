#!/usr/bin/env bash
# Compile a Rust library crate with the shared LLBC → Core → Oxc backend.
#
#   bash tools/compile_crate.sh [--certify[=require] | --start-from crate::NAME ...] \
#       AENEAS_BUNDLE CRATE_DIR BINDINGS.json OUTPUT.mjs
#
# Repeat --start-from for each public library function to extract and export.
# Charon keeps their dependencies. Rust still checks the entire library.
# Pass a single package directory. Package selection needs Python 3. Use 3.11+ for certificates.
# The default compiles the whole crate. Selection cannot be combined with --certify.
#
# Writes OUTPUT.mjs, OUTPUT.d.mts and the LLBC it was compiled from (OUTPUT.llbc).
# The module is self-contained. Lean is needed only when requesting certificates.
# Explicit byte wrappers also write OUTPUT.ll and OUTPUT.blocks.{llbc,mjs,d.mts}.
# Dependency and monomorphic roots have their own extraction policy.
# --certify checks the actual delivered module against the Aeneas model of
# the same LLBC, recording unsupported exports in OUTPUT.certified/report.json.
# --certify=require fails on any unverified export. See README.md.

set -euo pipefail

certify=
roots=()
while [[ ${1:-} == --start-from ]]; do
    if [[ ! ${2:-} =~ ^crate::([A-Za-z_][A-Za-z0-9_]*::)?[A-Za-z_][A-Za-z0-9_]*$ ||
          $2 == *::_ || $2 == crate::_::* ]]; then
        echo "--start-from expects crate::NAME or crate::MODULE::NAME" >&2
        exit 2
    fi
    roots+=("$2")
    shift 2
done
case ${1:-} in
    --certify|--certify=warn) certify=warn; shift ;;
    --certify=require) certify=require; shift ;;
    --certify=*) echo "--certify takes warn or require" >&2; exit 2 ;;
esac
if [[ -n $certify && ( ${#roots[@]} != 0 || ${1:-} == --start-from ) ]]; then
    echo "--start-from cannot be combined with --certify" >&2
    exit 2
fi
if [[ $# != 4 ]]; then
    echo "usage: $0 [--certify[=require] | --start-from crate::NAME ...] AENEAS_BUNDLE CRATE_DIR BINDINGS.json OUTPUT.mjs" >&2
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

selection=$(python3 -I -c '
import json, re, sys
with open(sys.argv[1]) as file:
    config = json.load(file)
def path(name):
    return isinstance(name, str) and re.fullmatch(r"[a-zA-Z_]\w*(?:::[a-zA-Z_]\w*)+", name, re.ASCII)
if "monomorphic" in config:
    mono = config["monomorphic"]
    deps = mono.get("include")
    if (len(config) != 1 or not path(mono.get("entry")) or not isinstance(deps, list)
            or not all(isinstance(d, str) and re.fullmatch(r"[a-zA-Z_]\w*", d, re.ASCII) for d in deps)):
        sys.exit("invalid monomorphic LLBC selection")
    print("mono:" + ",".join([mono["entry"], *deps]))
elif "dependency_root" in config or "byte_wrapper" in config:
    if config.get("fixed_arrays") is not True or not path(config.get("dependency_root")):
        sys.exit("a dependency root and fixed arrays are required")
    print(("wrapper:" if "byte_wrapper" in config else "dep:") + config["dependency_root"])
elif config.get("fixed_arrays"):
    print("fixed:")
else:
    print("ordinary:")' "$bindings")
if [[ $selection != ordinary:* && ( -n $certify || ${#roots[@]} != 0 ) ]]; then
    echo "Byte and fixed-array profiles cannot be combined with --certify or --start-from" >&2
    exit 2
fi
outputs=("$output" "${output%.mjs}.d.mts")
if [[ $selection == wrapper:* ]]; then
    outputs+=("${output%.mjs}.ll" "${output%.mjs}.blocks."{llbc,mjs,d.mts})
else
    outputs+=("${output%.mjs}.llbc")
fi
for dest in "${outputs[@]}"; do
    if [[ -d $dest || $dest -ef $bindings ]]; then
        echo "An output path conflicts with a directory or the input bindings: $dest" >&2
        exit 2
    fi
done

toolchain=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$app/rust-toolchain.toml")
if [[ $("$aeneas/charon" toolchain-version) != "$toolchain" ]]; then
    echo "The bundle's Charon expects $("$aeneas/charon" toolchain-version), this repository pins $toolchain." >&2
    exit 1
fi

# Multiple workspace members or binary targets can overwrite the same LLBC
# file. Even the unfiltered build must target the package at this path,
# including when its workspace has different default members.
package=$(
    cd "$crate"
    RUSTUP_TOOLCHAIN="$toolchain" cargo metadata --no-deps --format-version=1 --manifest-path Cargo.toml |
        python3 -I -c '
import json, sys
from pathlib import Path
manifest = Path("Cargo.toml").resolve()
metadata = sys.stdin.read()
if not metadata:
    sys.exit(1)
matches = [p["id"] for p in json.loads(metadata)["packages"] if Path(p["manifest_path"]).resolve() == manifest]
if len(matches) != 1:
    sys.exit("Expected a single Cargo library package. Pass a member directory for a virtual workspace.")
print(matches[0])'
)

# The same shared control-flow profile is used with and without certificates.
# The default compiler has no dependency on the legacy reference printer.
RUSTUP_TOOLCHAIN="$toolchain" cargo build --quiet --locked --bin llbc-emit-js \
    --features backend-js/compact-control --manifest-path "$app/emitter/Cargo.toml" \
    --target-dir "$app/target/compact-scanner"

# Generate each artifact on a fresh path. A failed extraction or emission
# must leave a previous successful compile intact.
stage=$(mktemp -d "$output_dir/.vetch-build.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
module="$stage/${output##*/}"
kernel=$module
if [[ $selection == wrapper:* ]]; then kernel="${module%.mjs}.blocks.mjs"; fi
llbc="${kernel%.mjs}.llbc"
emitter="$app/target/compact-scanner/debug/llbc-emit-js"
if (( ${#roots[@]} )); then
    # The compiler must own both visibility checking and the selected extraction.
    (
        cd "$crate"
        RUSTUP_TOOLCHAIN="$toolchain" "$emitter" "$llbc" "$module" "$bindings" \
            --cargo-roots "$aeneas/charon" "$package" "${roots[@]}"
    )
else
    emit_args=()
    (
        cd "$crate"
        root=${selection#*:}
        extract=(--preset=aeneas)
        if [[ $selection == mono:* ]]; then
            # Concrete tuple declarations are incompatible with the Aeneas preset.
            IFS=, read -r -a paths <<< "$root"
            extract=(--monomorphize --start-from "${paths[0]}"
                --reconstruct-fallible-operations --reconstruct-asserts
                --reconstruct-matches --reconstruct-panic-calls --inline-anon-consts)
            for dep in "${paths[@]:1}"; do extract+=(--include "$dep"); done
        elif [[ -n $root ]]; then
            extract+=(--start-from "$root" --include "${root%%::*}")
        fi
        RUSTUP_TOOLCHAIN="$toolchain" CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true \
            "$aeneas/charon" cargo "${extract[@]}" --sysroot=default --no-dedup-serialized-ast \
            --dest-file="$llbc" -- --lib --package "$package"
    )

    if [[ -n $certify ]]; then
        inventory="$stage/exports.json"
        emit_args=(--export-inventory "$inventory")
    fi
    "$emitter" "$llbc" "$kernel" "$bindings" ${emit_args[@]+"${emit_args[@]}"}
    if [[ $selection == wrapper:* ]]; then
        ir="${module%.mjs}.ll"
        (cd "$crate" && RUSTUP_TOOLCHAIN="$toolchain" cargo rustc --locked --release --lib --package "$package" -- \
            --emit="llvm-ir=$ir" -Cno-vectorize-loops -Cno-vectorize-slp \
            -Csymbol-mangling-version=v0 -Ccodegen-units=1)
        node "$app/tools/byte_wrapper.mjs" "$ir" "$bindings" "$kernel" "$module"
    fi
fi
for dest in "${outputs[@]}"; do
    [[ -s $stage/${dest##*/} ]] || { echo "Missing artifact ${dest##*/}" >&2; exit 1; }
done
# Do not present a previous run's certificates next to new bytes. A
# missing or modified Vetch manifest leaves all previous files untouched.
evidence="${output%.mjs}.certified"
if [[ -e $evidence || -L $evidence ]]; then
    python3 -B "$app/tools/certify_crate.py" --retire "$output" "$stage"
fi
if [[ $selection == wrapper:* ]]; then
    mv -f -- "$llbc" "$kernel" "${kernel%.mjs}.d.mts" "$ir" "$output_dir/"
else
    mv -f -- "$llbc" "${output%.mjs}.llbc"
fi
mv -f -- "${module%.mjs}.d.mts" "${output%.mjs}.d.mts"
mv -f -- "$module" "$output"
echo "Wrote $output and ${output%.mjs}.d.mts with the shared emitter"

# Verify the published module. Never substitute freshly emitted functions.
if [[ -n $certify ]]; then
    llbc="${output%.mjs}.llbc"
    require=()
    if [[ $certify == require ]]; then require=(--require); fi
    (
        cd "$aeneas/backends/lean"
        RUSTUP_TOOLCHAIN="$toolchain" lake env python3 "$app/tools/certify_crate.py" ${require[@]+"${require[@]}"} \
            "$app" "$aeneas" "$llbc" "$bindings" "$output" "$inventory"
    )
fi
