#!/usr/bin/env bash
# Extract only committed files from the independent production reference.
set -euo pipefail
if [[ $# -lt 1 ]]; then
    echo 'usage: bash tools/cli_equivalence/archive_oracle.sh NEW_DIRECTORY [PATH ...]' >&2
    exit 2
fi
mkdir "$1"
out=$(cd "$1" && pwd)
shift
cd "$(dirname "$0")/../.."
revision=3769bd9cf01e5d05ab036a0cef144ded7c1ea92b
tree=6f282140f402bd888eead287bcb3ac435e43e85f
source_repo=$PWD
if ! git cat-file -e "$revision^{commit}" 2>/dev/null; then
    source_repo="$PWD/target/production-oracle"
fi
[[ $(git -C "$source_repo" rev-parse "$revision^{tree}") == "$tree" ]]
git -C "$source_repo" archive "$revision" -- "$@" | tar -xf - -C "$out"
# Only full compiler archives need the new reader. Partial archives supply
# the original proof sources verbatim.
if [[ $# == 0 ]]; then
    patch -s -F 0 -d "$out" -p1 < tools/cli_equivalence/charon-343.patch
fi
