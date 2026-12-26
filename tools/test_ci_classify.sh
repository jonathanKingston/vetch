#!/usr/bin/env bash
# Run the real classifier on synthetic PR and push histories.
set -euo pipefail
script=$(cd "$(dirname "$0")" && pwd)/ci_classify.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/repo"
cd "$tmp/repo"
git init -q
git config user.name Test
git config user.email test@example.invalid
git config diff.renames true
commit() {
    git add -A
    git -c commit.gpgsign=false commit -qm fixture
    git rev-parse HEAD
}
echo 'fn main() {}' >main.rs
a=$(commit)
mv main.rs main.md
b=$(commit)
echo doc >>main.md
c=$(commit)
mkdir crates
mv main.md crates/README.md
d=$(commit)
mv crates/README.md public.md
f=$(commit)
mv public.md main.rs
g=$(commit)
git checkout -q --orphan unrelated
echo doc >other.md
e=$(commit)

failed=0
check() {
    local name=$1 expected=$2 from=$3 to=$4 real=${5-$4} event
    for event in push pull_request; do
        if git cat-file -e "$real^{commit}" 2>/dev/null; then
            git checkout -q --detach "$real"
        fi
        : >"$tmp/out"
        if EVENT=$event BASE_SHA=$from HEAD_SHA=$to BEFORE=$from AFTER=$to \
            GITHUB_OUTPUT="$tmp/out" bash "$script" >"$tmp/log" 2>&1 &&
            printf 'code=%s\nfull=%s\n' "$expected" "$expected" | cmp -s - "$tmp/out"; then
            echo "PASS $event $name"
        else
            echo "FAIL $event $name"
            cat "$tmp/log"
            failed=1
        fi
    done
}
check missing-base true 1111111111111111111111111111111111111111 "$c"
check missing-head true "$b" 1111111111111111111111111111111111111111
check zero true 0000000000000000000000000000000000000000 "$c"
check empty-base true '' "$c"
check empty-head true "$b" ''
check null true null "$c"
check tree true "$(git rev-parse "$b^{tree}")" "$c"
check invalid true HEAD "$c"
check source true "$a" "$b"
check destination true "$f" "$g"
check crate-source true "$d" "$f"
check crate-destination true "$c" "$d"
check docs false "$b" "$c"
check unrelated true "$a" "$e"
check unrelated-docs true "$c" "$e"
# A doc-only event diff must not classify a different checked-out tree as docs.
git checkout -q --detach "$g"
: >"$tmp/out"
if EVENT=push BEFORE=$b AFTER=$c GITHUB_OUTPUT="$tmp/out" bash "$script" >"$tmp/log" 2>&1 &&
   printf 'code=true\nfull=true\n' | cmp -s - "$tmp/out"; then
    echo "PASS push stale-checkout"
else
    echo "FAIL push stale-checkout"
    failed=1
fi
exit "$failed"
