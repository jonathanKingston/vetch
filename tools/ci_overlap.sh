#!/usr/bin/env bash
# Optional proof worker. A separate process group lets failure or cancellation
# stop its subprocesses before build.sh removes the shared staged inputs.
overlap_pid=
overlap_log=

overlap_start() {
    overlap_log=$1
    shift
    # The build's noninteractive Bash does not have job control enabled.
    set -m
    "$@" >"$overlap_log" 2>&1 &
    overlap_pid=$!
    set +m
}

overlap_stop() {
    local status=$?
    trap - EXIT
    if [[ -n $overlap_pid ]]; then
        kill -TERM -- "-$overlap_pid" 2>/dev/null || true
        wait "$overlap_pid" 2>/dev/null || true
        tail -40 "$overlap_log" >&2 || true
    fi
    exit "$status"
}

overlap_join() {
    [[ -n $overlap_pid ]] || return 0
    local status=0
    wait "$overlap_pid" || status=$?
    overlap_pid=
    cat "$overlap_log"
    return "$status"
}
