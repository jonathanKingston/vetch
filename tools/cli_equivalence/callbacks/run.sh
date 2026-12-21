#!/usr/bin/env bash
# Fresh callback evidence for the standalone or joined shared package.
set -euo pipefail
if [[ $# != 3 && $# != 5 ]]; then
  echo 'usage: bash tools/cli_equivalence/callbacks/run.sh AENEAS_BUNDLE ISOLATED_TARGET NEW_RUN [CLI_ROOT EXISTING_PROFILES]' >&2
  exit 2
fi
bundle=$(cd "$1" && pwd)
mkdir -p "$2"
target=$(cd "$2" && pwd)
mkdir "$3"
out=$(cd "$3" && pwd)
profiles="$out/profiles"
if [[ $# == 5 ]]; then
  joined=$(cd "$4" && pwd)
  profiles=$(cd "$5" && pwd)
fi
cd "$(dirname "$0")/../../.."
here=tools/cli_equivalence/callbacks
RUSTUP_TOOLCHAIN=$(sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
export RUSTUP_TOOLCHAIN CARGO_BUILD_JOBS=1 CARGO_PROFILE_DEV_DEBUG=0 CARGO_INCREMENTAL=0 LEAN_NUM_THREADS=1
rustc --print cfg | grep -x 'target_pointer_width="64"'
git rev-parse HEAD > "$out/revision"
mkdir "$out/inputs"
if [[ $# == 5 ]]; then
  # Reuse the verified tree and binaries from reference.sh and build.sh.
  # Copy only the original verifier, inputs and executable into this run.
  mkdir -p "$out/reference/tools" "$out/reference-target/debug"
  for file in host_callbacks.rs closure_callback.rs test_host_callbacks.py; do
    cp "$joined/reference/tools/$file" "$out/reference/tools/"
  done
  cp "$joined/target-reference/debug/llbc-emit-js" "$out/reference-target/debug/"
  cmp "$joined/target-reference/debug/llbc-emit-js" "$out/reference-target/debug/llbc-emit-js"
else
  bash tools/cli_equivalence/archive_oracle.sh "$out/reference"
fi
extract() {
  local input=$1 name=$2
  shift 2
  "$bundle/charon" rustc --preset=aeneas --sysroot=default --no-dedup-serialized-ast \
    --dest-file="$out/inputs/$name.llbc" -- --crate-type=lib --edition=2024 \
    --out-dir="$out/inputs" -C overflow-checks=on "$@" "$input"
}
for name in host_callbacks closure_callback; do
  cmp "$out/reference/tools/$name.rs" "tools/$name.rs"
  extract "tools/$name.rs" "$name-host" --crate-name="$name"
  extract "tools/$name.rs" "$name-wasm32" --crate-name="$name" --target=wasm32-unknown-unknown
done
extract "$here/other.rs" other
nice -n 15 rustc --edition=2024 -C overflow-checks=on "$here/native.rs" -o "$out/native"
if [[ $# == 3 ]]; then
  nice -n 15 cargo build --locked --offline -j1 --manifest-path "$out/reference/emitter/Cargo.toml" \
  --target-dir "$out/reference-target" --bin llbc-emit-js
  nice -n 15 bash tools/cli_equivalence/build.sh "$target" "$profiles" --audit
fi

mkdir "$out/runtime"
export LEAN_PATH="$out/runtime"
for name in ScalarEmitter LlbcCheckedAdd ScalarBranching; do
 nice -n 15 lean -j1 -DElab.async=false -DwarningAsError=true --root=proof -o "$out/runtime/$name.olean" "proof/$name.lean" > "$out/runtime/$name.log"
done
nice -n 15 lean -j1 -DwarningAsError=true --run proof/ScalarEmitMain.lean > "$out/runtime/scalar.mjs"
nice -n 15 env LEAN_PATH="$out/runtime" lean -j1 -DElab.async=false -DwarningAsError=true --root=tools/cli_equivalence/callbacks -o "$out/order.olean" tools/cli_equivalence/callbacks/CallbackOrder.lean 2>&1 | tee "$out/order.log"
for theorem in same_order overflow_stops late_throw append_preserves_order fresh_registration; do
  grep -Fxq "'CallbackOrder.$theorem' depends on axioms: [propext, Quot.sound]" "$out/order.log"
done

nice -n 15 node "$here/proof_controls.mjs" "$out"

mkdir "$out/legacy-verifier"
cp "$out/runtime/scalar.mjs" "$out/legacy-verifier/scalar.mjs"
# Reuse the frozen verifier and its original ESM assertions, without regenerating
# the candidate or accepting fixture alterations.
python3 -B - "$out" <<'PY'
from pathlib import Path
import sys, ast
out = Path(sys.argv[1])
sys.path.insert(0, str(out / 'reference/tools'))
from test_host_callbacks import verify_host_callbacks
verify_host_callbacks(out / 'reference-target/debug/llbc-emit-js',
                      out / 'inputs/host_callbacks-host.llbc', out / 'legacy-verifier')
tree = ast.parse((out / 'reference/tools/test_host_callbacks.py').read_text())
[source] = [ast.literal_eval(stmt.value) for stmt in ast.walk(tree)
            if isinstance(stmt, ast.Assign) and ast.unparse(stmt.targets[0]) == 'source']
(out / 'runtime/original.mjs').write_text(source)
PY
nice -n 15 node tools/cli_equivalence/callbacks/check.mjs "$out" "$profiles" "$out/audit" 2>&1 | tee "$out/audit.log"
