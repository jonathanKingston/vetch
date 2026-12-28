#!/usr/bin/env bash
# Run from any directory. Optional argument: absolute path to a compact todo-dom.mjs.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export LEAN_PATH="$work"
for model in JsCore JsCoreParse JsCoreMono TextParse JsCoreParseHelper JsCoreScalar JsCoreSym JsCoreSymMaps; do
  lean -j1 -DwarningAsError=true --root=proof -o "$work/$model.olean" "proof/$model.lean"
done
lean -j1 -DwarningAsError=true --root=proof proof/JsCoreSymSound.lean
lean -j1 -DwarningAsError=true tools/js_core_builtins/ArrayBrand.lean
lean -j1 -DwarningAsError=true tools/js_core_builtins/KeyOrder.lean
node tools/js_core_builtins/array.mjs
node tools/js_core_builtins/keys.mjs "$@"
