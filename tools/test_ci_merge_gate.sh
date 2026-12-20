#!/usr/bin/env bash
set -euo pipefail
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
n=0
for classification in success failure cancelled skipped ""; do
    for code in true false ""; do
        for full in true false ""; do
            for quick in success failure cancelled skipped ""; do
                for pinned in success failure cancelled skipped ""; do
                    expected=fail
                    if [[ $classification == success && $code == "$full" ]]; then
                        if [[ $code == false && $quick == skipped && $pinned == skipped ]] ||
                           [[ $code == true && $quick == success && $pinned == success ]]; then
                            expected=pass
                        fi
                    fi
                    if bash "$here/ci_merge_gate.sh" "$classification" "$code" "$full" "$quick" "$pinned" >/dev/null 2>&1; then
                        actual=pass
                    else
                        actual=fail
                    fi
                    if [[ $actual != "$expected" ]]; then
                        printf 'Expected %s, got %s for <%s,%s,%s,%s,%s>\n' \
                            "$expected" "$actual" "$classification" "$code" "$full" "$quick" "$pinned" >&2
                        exit 1
                    fi
                    ((n+=1))
                done
            done
        done
    done
done
printf 'Checked %s verdict combinations\n' "$n"
