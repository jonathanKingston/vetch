#!/usr/bin/env bash
# Called inside build.sh's Lake environment after ScannerValidation. The
# scanner replays and JsCore proofs read disjoint local modules. Neither
# branch starts a worker pool, and both must finish before the fuzz checks.
set -euo pipefail
stage=$1
app=$2
bundle=$3
check() { python3 "$app/tools/validation_timing.py" -- "$@"; }

check_scanners() {
    check node "$app/tools/test_shared_scanner.mjs" "$stage/scanner-native" \
        "$stage/scanner-unit-llbc.mjs" "$stage/dist/scanner.mjs" "$stage/checked-scanner"
    if [[ -n ${LLBC_RETIREMENT_INPUTS:-} ]]; then
        cp "$stage/scanner-unit-llbc.mjs" "$stage/scanner-unit-llbc.d.mts" "$LLBC_RETIREMENT_INPUTS/"
        check bash "$app/tools/cli_equivalence/historical_scanner.sh" "$bundle" "$LLBC_RETIREMENT_INPUTS/historical-scanner"
    fi
}

check_js_core() {
    # One JavaScript specification for every validator, checked against Node
    # on random programs and on the shipped counter and scanner modules.
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCore.olean" "$app/proof/JsCore.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreText.olean" "$app/proof/JsCoreText.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreParse.olean" "$app/proof/JsCoreParse.lean"
    mkdir -p "$stage/JsCore"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCore/Reflect.olean" "$app/proof/JsCore/Reflect.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreRun.olean" "$app/proof/JsCoreRun.lean"
    check lean -j1 -DwarningAsError=true --root="$app/tools/fixtures" "$app/tools/fixtures/JsCoreScopeProbe.lean"
    # The symbolic executor for emitted exports and its soundness proof.
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreMono.olean" "$app/proof/JsCoreMono.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreSort.olean" "$app/proof/JsCoreSort.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/TextParse.olean" "$app/proof/TextParse.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreScalar.olean" "$app/proof/JsCoreScalar.lean"
    # `$parse_decimal` and `$parsed_or`, proved once against JsCore.
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreParseHelper.olean" "$app/proof/JsCoreParseHelper.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreSym.olean" "$app/proof/JsCoreSym.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreSymMaps.olean" "$app/proof/JsCoreSymMaps.lean"
    check lean -DwarningAsError=true --root="$app/proof" -o "$stage/JsCoreSymSound.olean" "$app/proof/JsCoreSymSound.lean"
    check lean -j1 -DwarningAsError=true --root="$app/proof" "$app/proof/JsCoreDenseTests.lean"
}

if [[ ${VETCH_BUILD_SHARD:-all} == certs ]]; then
    check_js_core
elif [[ $VETCH_LEAN_BUILD_WORKERS == 1 ]]; then
    check_scanners
    check_js_core
else
    check_scanners &
    scanner_pid=$!
    check_js_core &
    core_pid=$!
    # Join both even on failure so the parent can safely remove the stage.
    # If both fail, return the failure that would come first in a serial run.
    scanner_status=0
    core_status=0
    wait "$scanner_pid" || scanner_status=$?
    wait "$core_pid" || core_status=$?
    exit "$((scanner_status ? scanner_status : core_status))"
fi
