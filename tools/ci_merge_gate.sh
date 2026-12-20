#!/usr/bin/env bash
# Given the classifier outputs and job conclusions, decide one required check.
set -euo pipefail

if [[ ${1-} != success ]]; then
    echo "Classification did not pass (${1:-missing})." >&2
    exit 1
fi

case "${2-}:${3-}:${4-}:${5-}" in
    false:false:skipped:skipped)
        echo "Merge gate passed: documentation-only change, both tiers skipped."
        ;;
    true:true:success:success)
        echo "Merge gate passed: both verification tiers succeeded."
        ;;
    *)
        printf 'Merge gate refused: code=%s full=%s quick=%s pinned=%s\n' \
            "${2:-missing}" "${3:-missing}" "${4:-missing}" "${5:-missing}" >&2
        exit 1
        ;;
esac
