#!/usr/bin/env bash
# Regenerate and kernel-check the actual pinned Aeneas model, not a hand copy.
set -euo pipefail
bundle=$(cd -- "${1:?Pass the Vetch-pinned Aeneas bundle directory}" && pwd)
here=$(cd -- "$(dirname -- "$0")" && pwd)
lean=${LEAN:-lean}
case $("$lean" --version) in
  "Lean (version 4.36.0,"*) ;;
  *) echo 'Expected Lean 4.36.0' >&2; exit 1 ;;
esac
test "$("$bundle/aeneas" -version)" = 'aeneas nightly-2026.12.21-6aaefc2'
test "$("$bundle/charon" toolchain-version)" = nightly-2026-11-25
# An unpacked complete bundle may supply the compiled modules here. For a
# separate proof cache, provide its library and dependencies via LEAN_PATH.
compiled="$bundle/backends/lean/.lake"
if [[ -f "$compiled/build/lib/lean/Aeneas.olean" ]]; then
    export LEAN_PATH="$compiled/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
    for lib in "$compiled"/packages/*/.lake/build/lib/lean; do
        if [[ -d "$lib" ]]; then export LEAN_PATH="$LEAN_PATH:$lib"; fi
    done
fi
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
cp "$here/explicit.rs" "$here/ExplicitProof.lean" "$here/../../lean-toolchain" .
"$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
    --dest-file=explicit.llbc -- --crate-type=lib --edition=2024 explicit.rs > charon.log 2>&1 || { cat charon.log; exit 1; }
jq -e '.has_errors == false' explicit.llbc >/dev/null
"$bundle/aeneas" -backend lean -dest . explicit.llbc
export LEAN_PATH="$work${LEAN_PATH:+:$LEAN_PATH}"
"$lean" -DwarningAsError=true -o Explicit.olean Explicit.lean
"$lean" -DwarningAsError=true ExplicitProof.lean > axioms.log
test "$(grep -c 'depends on axioms' axioms.log)" = 3
if grep 'depends on axioms' axioms.log | grep -v '\[propext, Classical.choice, Quot.sound\]$'; then
    echo 'Unexpected proof axiom set' >&2
    exit 1
fi
cat axioms.log
