#!/usr/bin/env bash
# Decide which CI tiers run for this event; see CI.md, "CI tiers".
# Writes code=true|false, full=true|false and site=true|false to $GITHUB_OUTPUT (stdout otherwise).
#   code: anything other than documentation changed, so the quick tier runs.
#   full: the ~85-minute pinned gate runs (currently whenever code is true).
set -euo pipefail

out=${GITHUB_OUTPUT:-/dev/stdout}
zero=0000000000000000000000000000000000000000

# Markdown and images are documentation, except under crates/: core-ir's
# README.md is compiled into its rustdoc, so crate docs run doctests.
is_site_presentation() {
    [[ $1 =~ ^website/([A-Za-z0-9_-]+/)*[A-Za-z0-9_.-]+\.(html|css|svg)$ ]] &&
        [[ "/$1/" != */source/* && "/$1/" != */vendor/* && "/$1/" != */dist/* ]]
}

is_docs() {
    case $1 in
        crates/* | website/*) return 1 ;;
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
        if valid_sha "${BEFORE-}" && valid_sha "${AFTER-}"; then
            classify_diff "$BEFORE" "$AFTER"
        fi
        ;;
    *)
        changed=(manual-dispatch)
        ;;
esac

code=false
site=false
for path in "${changed[@]}"; do
    case $path in website/*) site=true ;; esac
    if ! is_docs "$path" && ! is_site_presentation "$path"; then
        code=true
        printf 'Full verification required for: %q\n' "$path"
    fi
done
if [[ $code == false ]]; then
    echo "No compiler-affecting changes (${#changed[@]} files)."
fi

full=$code
echo "code=$code full=$full site=$site"
{
    echo "code=$code"
    echo "full=$full"
    echo "site=$site"
} >> "$out"
