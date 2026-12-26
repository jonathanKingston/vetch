#!/usr/bin/env bash
set -euo pipefail
bash tools/lint_rust.sh
python3 -B -m unittest discover -s tools -p 'test_validation_tooling.py' -v
python3 -B tools/lane_shadow/core.py run "$1"
