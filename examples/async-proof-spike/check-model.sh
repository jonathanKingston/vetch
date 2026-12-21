#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$here"
"${LEAN:-lean}" -DwarningAsError=true --run Model.lean >"$work/lean"
grep -E '^[0-9]' "$work/lean" >"$work/lean.rows"
grep 'depends on axioms' "$work/lean"
if grep -q 'sorryAx' "$work/lean"; then exit 1; fi
"${RUSTC:-rustc}" --edition=2024 native_table.rs -o "$work/rust"
"$work/rust" >"$work/rust.rows"
test "$(wc -l <"$work/lean.rows" | tr -d ' ')" = 256
cmp "$work/lean.rows" "$work/rust.rows"
printf 'All 65,536 byte state/event pairs matched.\n'
