#!/usr/bin/env bash
set -euo pipefail
stage=$1
bash tools/cli_equivalence/prefetch_oracle.sh
bash tools/cli_parity/run.sh "$AENEAS_DIR" "$stage/emitter" "$stage/cli"
bash tools/lane_shadow/compact.sh "$stage"
bash tools/cli_equivalence/verify.sh "$AENEAS_DIR" "$stage/cli-package" "$stage/cli" "$stage/compact"
python3 -B tools/lane_shadow/browser.py cli "$stage"
