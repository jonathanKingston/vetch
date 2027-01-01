#!/usr/bin/env bash
set -euo pipefail
root=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# Check concurrent progress and that the parent may consume outputs only after join.
(
    source "$root/ci_overlap.sh"
    trap overlap_stop EXIT
    overlap_start "$tmp/success.log" bash -ec '
        for ((i=0; i<100; i++)); do
            if [[ -f $1/foreground ]]; then touch "$1/side"; exit 0; fi
            sleep .02
        done
        exit 3
    ' _ "$tmp"
    touch "$tmp/foreground"
    overlap_join
    test -f "$tmp/side"
)

# A failed worker must fail the build before publication.
if bash -ec '
    source "$1/ci_overlap.sh"
    trap overlap_stop EXIT
    overlap_start "$2/failed.log" bash -c "exit 37"
    overlap_join
    touch "$2/published"
' _ "$root" "$tmp"; then
    echo "failed proof was ignored" >&2
    exit 1
else
    test "$?" -eq 37
    test ! -e "$tmp/published"
fi

# A foreground failure must terminate the worker and its child process group
# and must keep the original foreground exit code.
cat >"$tmp/descendant.py" <<'PYTHON'
from pathlib import Path
import signal
import sys

root = Path(sys.argv[1])

def stop(*_):
    (root / "descendant-stopped").touch()
    sys.exit(0)

signal.signal(signal.SIGTERM, stop)
(root / "descendant").touch()
signal.pause()
PYTHON
if bash -ec '
    source "$1/ci_overlap.sh"
    trap overlap_stop EXIT
    overlap_start "$2/cancel.log" bash -ec "python3 \"\$1/descendant.py\" \"\$1\" & wait" _ "$2"
    for ((i=0; i<100; i++)); do
        if [[ -f $2/descendant ]]; then exit 43; fi
        sleep .02
    done
    exit 3
' _ "$root" "$tmp"; then
    echo "foreground failure was ignored" >&2
    exit 1
else
    test "$?" -eq 43
fi
for ((i=0; i<100; i++)); do
    if [[ -f $tmp/descendant-stopped ]]; then
        printf 'Overlap, worker failure, and process-group cancellation passed.\n'
        exit 0
    fi
    sleep .02
done
echo "proof descendant did not receive cancellation" >&2
exit 1
