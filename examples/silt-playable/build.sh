#!/bin/sh
# SPDX-License-Identifier: AGPL-3.0-or-later
# Run from anywhere. Pass a fresh directory for the four local outputs.
set -eu
if [ "$#" -ne 1 ]; then
    printf 'usage: %s OUTPUT_DIRECTORY\n' "$0" >&2
    exit 2
fi
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd -P)
root=${VETCH_ROOT:-$(CDPATH='' cd -- "$src/../.." && pwd -P)}
out=$1
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cp "$src"/demo.rs "$src"/scene.rs "$src"/bindings.json "$stage/"
"${VETCH_BROWSER_BINDGEN:?}" "$stage/bindings.json" --rust-declarations "$stage/imports.rs"
python3 "$root/tools/build_demo.py" "$stage/demo.rs" "$out/stage-core.mjs" \
    --browser-bindings "$stage/bindings.json" --browser-output "$out/stage-host.mjs"
cp "$src/index.html" "$src/style.css" "$out/"
