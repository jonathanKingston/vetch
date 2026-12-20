#!/usr/bin/env bash
# Browser proofs area (tools/ci_areas.py): the scope runtime, guard and storage
# proofs and their Node differential tests and mutants.
#   check DIR    run the checks. DIR holds dom-checked.mjs and dom-idl.mjs, and
#                LEAN_PATH holds BrowserBoundary and its imports (tools/build.sh).
#   standalone   build those prerequisites, then check (pull request CI).
set -euo pipefail
app=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$app"

check() {
    local dir=$1
    lean -DwarningAsError=true --root=proof -o "$dir/BrowserGuardsSound.olean" proof/BrowserGuardsSound.lean
    lean -DwarningAsError=true --root=proof proof/BrowserStorage.lean
    # The guards in dom-checked.mjs are printed from the model BrowserGuardsSound.lean proves
    # against decode; check the printed JavaScript against that model in Node.
    lean -DwarningAsError=true --run proof/BrowserBoundary.lean guards > "$dir/browser-guards.mjs"
    node tools/browser_guards_diff.mjs "$dir/browser-guards.mjs"
    python3 tools/test_browser_guards_mutants.py "$dir/browser-guards.mjs"
    # BrowserStorage.lean proves stored snapshots read back; check its JSON model against V8.
    node tools/browser_storage_diff.mjs
    # The scope runtime in dom-checked.mjs (start, stop, dispatch, handles, listeners, timers)
    # against the Lean model in BrowserRuntime.lean, with the generated dom-idl.mjs beside it.
    lean -DwarningAsError=true --root=proof -o "$dir/BrowserRuntime.olean" proof/BrowserRuntime.lean
    lean -DwarningAsError=true --root=proof proof/BrowserRuntimeSound.lean
    node tools/browser_runtime_diff.mjs "$dir"
    python3 tools/test_browser_runtime_mutants.py "$dir"
}

case ${1-} in
    check)
        [[ $# == 2 ]] || { echo "usage: $0 check DIR" >&2; exit 2; }
        check "$2"
        ;;
    standalone)
        dir=$(mktemp -d)
        trap 'rm -rf -- "$dir"' EXIT
        toolchain=$(sed -n 's/^channel = "\(.*\)"$/\1/p' rust-toolchain.toml)
        RUSTUP_TOOLCHAIN="$toolchain" cargo build --locked --manifest-path emitter/Cargo.toml \
            --target-dir target/emitter --bin webidl-dom-bindgen
        target/emitter/debug/webidl-dom-bindgen node_modules/@webref/idl "$dir"
        python3 tools/proof_areas/compile_lean.py "$dir" proof/BrowserBoundary.lean
        export LEAN_PATH="$dir${LEAN_PATH:+:$LEAN_PATH}"
        lean -DwarningAsError=true --run proof/BrowserBoundary.lean js > "$dir/dom-checked.mjs"
        check "$dir"
        ;;
    *)
        echo "usage: $0 check DIR | standalone" >&2
        exit 2
        ;;
esac
