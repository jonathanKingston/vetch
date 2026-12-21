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

for dest in "$output" "${output%.mjs}.llbc" "${output%.mjs}.d.mts"; do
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
llbc="${module%.mjs}.llbc"
extract=()
emit_args=()
nested=
if (( ${#roots[@]} )); then
    for path in "${roots[@]}"; do
        if [[ $path == crate::*::* ]]; then nested=1; fi
        extract+=("--start-from=$path")
    done
    # A public function can call another public function. Export only the
    # requested roots, even when Charon has retained both in the same LLBC.
    emit_args=(--selected-roots "${roots[@]}")
fi
emitter="$app/target/compact-scanner/debug/llbc-emit-js"
if [[ -n $nested ]]; then
    # The compiler must own both visibility checking and the selected extraction.
    (
        cd "$crate"
        RUSTUP_TOOLCHAIN="$toolchain" "$emitter" "$llbc" "$module" "$bindings" \
            --cargo-roots "$aeneas/charon" "$package" "${roots[@]}"
    )
else
    extract+=(-- --lib --package "$package")
    (
        cd "$crate"
        RUSTUP_TOOLCHAIN="$toolchain" CARGO_PROFILE_DEV_OVERFLOW_CHECKS=true \
            "$aeneas/charon" cargo --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
            --dest-file="$llbc" ${extract[@]+"${extract[@]}"}
    )

    if [[ -n $certify ]]; then
        inventory="$stage/exports.json"
        emit_args=(--export-inventory "$inventory")
    fi
    "$emitter" "$llbc" "$module" "$bindings" ${emit_args[@]+"${emit_args[@]}"}
fi
# Do not present a previous run's certificates next to new bytes. A
# missing or modified Vetch manifest leaves all previous files untouched.
evidence="${output%.mjs}.certified"
if [[ -e $evidence || -L $evidence ]]; then
    python3 -B "$app/tools/certify_crate.py" --retire "$output" "$stage"
fi
mv -f -- "$llbc" "${output%.mjs}.llbc"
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
