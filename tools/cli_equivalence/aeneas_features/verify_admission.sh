#!/usr/bin/env bash
# Reuse the audit build for the CLI refusal suite and current byte programs.
# Reuse the matching audit build and Lean stage. Every compiler invocation
# and every positive and negative certificate still gets a fresh directory.
set -euo pipefail
if [[ $# != 6 && ( $# != 7 || ${7:-} != --chrome-no-sandbox ) ]]; then
    echo 'usage: bash verify_admission.sh BUNDLE STAGE AUDIT_BUILD CLI_WORK CHROME NEW_DIRECTORY [--chrome-no-sandbox]' >&2
    exit 2
fi
bundle=$(cd "$1" && pwd)
stage=$(cd "$2" && pwd)
build=$(cd "$3" && pwd)
work=$(cd "$4" && pwd)
chrome=$(command -v "$5")
chrome=$(realpath "$chrome")
test -x "$chrome"
mkdir "$6"
out=$(cd "$6" && pwd)
cd "$(dirname "$0")/../../.."
# The exporter may run inside a fresh evidence directory outside the checkout.
ELAN_TOOLCHAIN=$(cat lean-toolchain)
export ELAN_TOOLCHAIN
checks=tools/cli_equivalence/aeneas_features
export RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export LEAN_NUM_THREADS=1
deps=$(cd "$bundle/backends/lean" && lake env printenv LEAN_PATH)
export LEAN_PATH="$stage:$deps"
pkg="$out/package"
node tools/cli_equivalence/link.mjs --aeneas "$bundle" "$stage" "$(command -v lean)" \
    "$out/plain" "$build/baseline.jsonl" "$build/dispatch.jsonl" "$build/control.jsonl"
node tools/cli_equivalence/link.mjs --aeneas-reviewed "$bundle" "$stage" "$(command -v lean)" \
    --dispatch-source "$work/inputs/original" "$pkg" "$build/baseline.jsonl" "$build/dispatch.jsonl" "$build/control.jsonl"
node "$checks/public_dispatch_inputs.mjs" "$pkg" "$work/inputs/original" "$out/dispatch-inputs"
for kind in '' byte_ record_ observer_ word_ generic_ result_ cast_; do
    node "$checks/public_${kind}controls.mjs" "$pkg/aeneas-emit-js" "$work" "$out/${kind}controls"
done
node "$checks/public_host_controls.mjs" "$pkg/aeneas-emit-js" "$out/plain/aeneas-emit-js" "$work" "$out/host_controls"
node "$checks/source_routes.mjs" "$pkg" "$build" "$work" "$out/source-routes"
node "$checks/public_refusals.mjs" "$pkg" "$work" "$out/refusals" "$bundle/charon"
node "$checks/public_switch_policy.mjs" "$pkg/aeneas-emit-js" "$out/plain/aeneas-emit-js" "$work" "$out/switch-policy"
node "$checks/public_supplement.mjs" "$pkg" "$work" "$build" "$out/supplement"
for arch in host wasm32; do
    dir="$out/supplement/evidence/switch-$arch-candidate"
    node "$checks/public_switch_controls.mjs" "$build" "$dir" "$out/supplement/candidate/switch-$arch.mjs" "$out/switch-$arch-controls"
    node "$checks/public_switch_proofs.mjs" "$stage" "$dir" "$out/switch-$arch-proofs"
done
node "$checks/public_byte_browser.mjs" --switches "$chrome" "$out/supplement" "$out/switch-browser" "${@:7}"
