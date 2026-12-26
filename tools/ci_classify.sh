#!/usr/bin/env bash
# Decide which CI tiers run for this event; see docs/ci.md, "CI tiers".
# Writes code=true|false and full=true|false to $GITHUB_OUTPUT (stdout otherwise).
#   code: anything other than documentation changed, so the quick tier runs.
#   full: the ~85-minute pinned gate runs (currently whenever code is true).
set -euo pipefail

out=${GITHUB_OUTPUT:-/dev/stdout}
zero=0000000000000000000000000000000000000000

# Markdown and images are documentation, except under crates/: core-ir's
# README.md is compiled into its rustdoc, so crate docs run doctests.
is_docs() {
    case $1 in
        crates/*) return 1 ;;
        *.md | *.png | *.jpg | *.svg) return 0 ;;
        *) return 1 ;;
    esac
}

# Accept only event commit IDs. Empty operands in A...B imply HEAD.
valid_sha() {
    [[ $1 =~ ^[0-9a-f]{40}$ && $1 != "$zero" ]] &&
        git cat-file -e "$1^{commit}" 2>/dev/null
}

# Check Git's status before consuming any paths. A failed diff may emit
# partial output. Disable rename detection to classify both paths.
changed=(unknown-history)
classify_diff() {
    local paths
    paths=$(mktemp)
    if git diff --no-renames --name-only -z "$@" -- >"$paths"; then
        mapfile -d '' -t changed <"$paths"
    fi
    rm -f "$paths"
}

case ${EVENT-} in
    pull_request)
        if valid_sha "${BASE_SHA-}" && valid_sha "${HEAD_SHA-}"; then
            classify_diff "$BASE_SHA...$HEAD_SHA"
        fi
        ;;
    push)
        if valid_sha "${BEFORE-}" && valid_sha "${AFTER-}" &&
           [[ "$BEFORE" != "$AFTER" && $(git rev-parse --verify HEAD) == "$AFTER" ]] &&
           git merge-base --is-ancestor "$BEFORE" "$AFTER"; then
            classify_diff "$BEFORE" "$AFTER"
        fi
        ;;
    *)
        changed=(manual-dispatch)
        ;;
esac

code=false
for path in "${changed[@]}"; do
    if ! is_docs "$path"; then
        code=true
        printf 'Non-documentation change: %q\n' "$path"
        break
    fi
done
if [[ $code == false ]]; then
    echo "Only documentation changed (${#changed[@]} files); skipping both tiers."
fi

full=$code

echo "code=$code full=$full"
{
    echo "code=$code"
    echo "full=$full"
} >> "$out"
