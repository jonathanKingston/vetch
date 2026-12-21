#!/usr/bin/env bash
# Focused comparison against the reviewed production invocations.
# Reuse the matching audit build and Lean stage. Every compiler invocation
# and every positive and negative certificate still gets a fresh directory.
set -euo pipefail
if [[ $# != 6 ]]; then
    echo 'usage: bash verify_positional.sh BUNDLE STAGE AUDIT_BUILD CLI_WORK CHROME NEW_DIRECTORY' >&2
    exit 2
fi
bash "$(dirname "$0")/verify_admission.sh" "$@"
bundle=$(cd "$1" && pwd)
stage=$(cd "$2" && pwd)
build=$(cd "$3" && pwd)
work=$(cd "$4" && pwd)
chrome=$(realpath "$5")
test -x "$chrome"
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
node "$checks/public_commands.mjs" --application "$pkg" "$work" "$out/application"
PYTHONPATH=tools python3 -B -c 'import sys
from pathlib import Path
from verify import verify_revised_todo_browser
verify_revised_todo_browser(sys.argv[1], False, Path(sys.argv[2]), "aeneas")' "$chrome" "$out/application/app"
node "$checks/public_commands.mjs" --cycles "$pkg" "$work" "$out/cycles"
node "$checks/public_cycle_proofs.mjs" "$bundle" "$stage" "$out/cycles" "$out/cycle-proofs"
node "$checks/public_commands.mjs" --models "$pkg" "$work" "$out/models"
node "$checks/public_model_proofs.mjs" "$bundle" "$stage" "$build" "$out/models" "$out/model-proofs"
node "$checks/public_commands.mjs" --codecs "$pkg" "$work" "$out/codecs"
node "$checks/public_codec_proofs.mjs" "$bundle" "$stage" "$build" "$out/codecs" "$out/codec-proofs"
node "$checks/public_commands.mjs" --callbacks "$pkg" "$work" "$out/callbacks"
node "$checks/public_callback_proofs.mjs" "$bundle" "$stage" "$build" "$out/callbacks" "$out/callback-proofs"
node "$checks/public_commands.mjs" --hosts "$pkg" "$work" "$out/hosts"
node "$checks/public_host_proofs.mjs" "$stage" "$out/hosts" "$out/host-proofs"
node "$checks/public_commands.mjs" --results "$pkg" "$work" "$out/results"
node "$checks/public_result_proofs.mjs" "$bundle" "$stage" "$build" "$out/results" "$out/result-proofs"
node "$checks/public_commands.mjs" --payloads "$pkg" "$work" "$out/payloads"
node "$checks/public_payload_proofs.mjs" "$bundle" "$stage" "$build" "$out/payloads" "$out/payload-proofs"
node "$checks/public_commands.mjs" --generics "$pkg" "$work" "$out/generics"
node "$checks/public_word_proofs.mjs" --generic "$stage" "$out/generics/evidence/generics-first" "$out/generic-proofs"
node "$checks/public_commands.mjs" --words "$pkg" "$work" "$out/words"
node "$checks/public_word_proofs.mjs" "$stage" "$out/words/evidence/bit_ops-first" "$out/bit-proofs"
node "$checks/public_method_proofs.mjs" "$bundle" "$stage" "$build" "$out/words" "$out/method-proofs"
node "$checks/public_commands.mjs" --observers "$pkg" "$work" "$out/observers"
node "$checks/public_observer_proofs.mjs" "$stage" "$out/observers" "$out/enum-proofs"
node "$checks/public_fixed_proofs.mjs" "$bundle" "$stage" "$build" "$out/observers" "$out/fixed-proofs"
node "$checks/public_commands.mjs" --records "$pkg" "$work" "$out/records"
node "$checks/public_record_proofs.mjs" "$stage" "$out/records" "$out/record-proofs"
node "$checks/public_commands.mjs" --bytes "$pkg" "$work" "$out/bytes"
node "$checks/public_byte_proofs.mjs" "$bundle" "$stage" "$build" "$out/bytes" "$out/byte-proofs"
node "$checks/check_loop_add.mjs" "$build" "$pkg" "$out/bytes/evidence/scanner-host-first/unit.json" \
    "$out/byte-proofs/scanner-host/selection.json" "$out/bytes/evidence/guard-4-first" "$out/loop-profile"
node "$checks/public_byte_browser.mjs" "$chrome" "$out/bytes" "$out/browser"
node "$checks/public_commands.mjs" "$pkg" "$work" "$out/scalars"
node "$checks/public_proof_controls.mjs" "$stage" "$out/scalars/evidence/counter-first" "$out/counter-proofs"
PYTHONPATH=tools python3 -B -c 'import sys
from pathlib import Path
from verify_shared_counter import verify_shared_counter_browser
verify_shared_counter_browser(sys.argv[1], False, Path(sys.argv[2]))' "$chrome" "$out/scalars/counter"
# Keep an independent receipt before the three-root replay. A complete
# comparison also requires both dispatcher builds and Chromium acceptance.
node "$checks/positional_report.mjs" "$out" --before-dispatch
node "$checks/public_commands.mjs" --dispatch "$pkg" "$work" "$out/dispatch"
PYTHONPATH=tools python3 -B -c 'import sys
from pathlib import Path
from verify import verify_shared_todo_browser
verify_shared_todo_browser(sys.argv[1], False, Path(sys.argv[2]), "aeneas")' "$chrome" "$out/dispatch/app"
node "$checks/positional_report.mjs" "$out"
