#!/usr/bin/env bash
# Given the classifier outputs and job conclusions, decide one required check.
set -euo pipefail

# The full gate runs on two runners ("Pinned Linux verification" and
# "Pinned Linux certificates"); both must reach the same conclusion.
if [[ ${8-missing} != "${5-}" ]]; then
    echo "Certificate shard '${8-missing}' does not match the full gate '${5-}'." >&2
    exit 1
fi

if [[ ${1-} != success ]]; then
    echo "Classification did not pass (${1:-missing})." >&2
    exit 1
fi

# The website job runs only when website inputs changed (arguments 11 and 12).
case "${11-}:${12-}" in
    true:success|false:skipped) ;;
    *)
        printf 'Merge gate refused: site=%s website=%s\n' "${11:-missing}" "${12:-missing}" >&2
        exit 1
        ;;
esac

case "${2-}:${3-}:${4-}:${5-}:${6-}:${7-}" in
    false:false:skipped:skipped::skipped)
        echo "Merge gate passed: compiler checks intentionally skipped; website verdict valid."
        ;;
    true:true:success:success:full:skipped)
        # Require a fresh comparison from both jobs, including all declarations.
        if ! [[ ${9-} =~ ^[0-9a-f]{64}$ && ${9-} == "${10-}" ]]; then
            echo "Stores module and declaration receipts are missing, invalid or different." >&2
            exit 1
        fi
        echo "Stores JS and declarations matched across jobs ($9)."
        echo "Merge gate passed: both verification tiers succeeded."
        ;;
    true:true:success:skipped:browser-proofs:success)
        [[ ${11} == false ]] || { echo "Merge gate refused: mixed changes require full verification." >&2; exit 1; }
        echo "Merge gate passed: quick checks and browser proof area succeeded."
        ;;
    *)
        printf 'Merge gate refused: code=%s full=%s quick=%s pinned=%s route=%s area=%s\n' \
            "${2:-missing}" "${3:-missing}" "${4:-missing}" "${5:-missing}" "${6:-missing}" "${7:-missing}" >&2
        exit 1
        ;;
esac
