#!/usr/bin/env bash
# Run the real classifier on synthetic PR and push histories.
set -euo pipefail
script=$(cd "$(dirname "$0")" && pwd)/ci_classify.sh
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cd "$tmp"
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
git checkout -q "$g"
mkdir -p website/demo website/vendor
echo '<p>Site</p>' >website/index.html
echo 'p {}' >website/demo/style.css
site=$(commit)
echo '<svg/>' >website/demo/marks.svg
site_svg=$(commit)
echo 'export {}' >website/demo/engine.mjs
site_js=$(commit)
echo wasm >website/demo/engine.wasm
site_wasm=$(commit)
echo '<p>Vendor</p>' >website/vendor/sample.html
site_vendor=$(commit)
echo '// change' >>main.rs
echo '<p>Updated</p>' >>website/index.html
site_mixed=$(commit)
mv main.rs website/moved.html
site_rename=$(commit)

failed=0
check() {
    local name=$1 expected=$2 from=$3 to=$4 site_expected=${5:-false} event
    for event in push pull_request; do
        : >out
        if EVENT=$event BASE_SHA=$from HEAD_SHA=$to BEFORE=$from AFTER=$to \
            GITHUB_OUTPUT="$tmp/out" bash "$script" >log 2>&1 &&
            printf 'code=%s\nfull=%s\nsite=%s\n' "$expected" "$expected" "$site_expected" | cmp -s - out; then
            echo "PASS $event $name"
        else
            echo "FAIL $event $name"
            cat log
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
check site-only false "$g" "$site" true
check site-svg false "$site" "$site_svg" true
check site-js true "$site_svg" "$site_js" true
check site-wasm true "$site_js" "$site_wasm" true
check site-vendor true "$site_wasm" "$site_vendor" true
check site-mixed true "$site_vendor" "$site_mixed" true
check site-source-rename true "$site_mixed" "$site_rename" true
exit "$failed"
