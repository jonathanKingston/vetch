#!/usr/bin/env bash
# Save only compiler modules from this invocation before build.sh removes
# its temporary directory. Never import a fixture, old unit or proof receipt.
set -euo pipefail
if [[ $# != 2 ]]; then
    echo 'usage: bash retain_stage.sh BUILD_STAGE NEW_STAGE' >&2
    exit 2
fi
src=$(cd "$1" && pwd)
mkdir "$2"
proof=$(cd "$(dirname "$0")/../../../proof" && pwd)
for source in "$proof"/*.lean; do
    name=${source##*/}
    name=${name%.lean}
    [[ -s "$src/$name.olean" ]] || continue
    for suffix in olean olean.private olean.server ir ir.sig; do
        file="$src/$name.$suffix"
        if [[ -f "$file" ]]; then
            cp "$file" "$2/"
            cmp "$file" "$2/$name.$suffix"
        fi
    done
done
for name in ExportAeneasScalar AeneasFunctionalLoops AeneasScalarMatcher AeneasEncoding; do
    test -s "$2/$name.olean"
done
