"""Verify the checked byte-sum updates in fresh shared compact modules.

After building the compact profile, run
    python3 tools/check_byte_sums.py "$AENEAS_DIR"
The full gate supplies its own freshly built JsCore directory via --stage.
"""

import argparse
import json
from pathlib import Path
from shutil import copyfile
import subprocess
import tempfile

from toolchain_preflight import extraction_env
from verify import extract_fixture
from verify_byte_predicates import _compositions


ROOT = Path(__file__).resolve().parents[1]
CLAIMS = ("byte_parses", "word_parses", "wide_parses", "changed_parses",
          "boundary", "overflow", "changed_limit", "widened",
          "byte_step", "word_step", "wide_step", "wide_prefix")


def emit(bundle, emitter, env, folder):
    definitions = dict(_compositions())
    source = folder / "sums.rs"
    source.write_text("\n".join(definitions[f"bytes_sum_{ty}_copy"] for ty in ("u8", "u32", "usize")))
    for target, flags, widths, size in (
        ("wasm", ("--target=wasm32-unknown-unknown",), ("u8", "u32", "usize"), 4),
        ("host", (), ("usize",), 8),
    ):
        llbc = extract_fixture(target, bundle, env, folder, source, rust_flags=flags)
        data = json.loads(llbc.read_bytes())
        if (data["has_errors"] is not False
                or data["translated"]["target_information"][0]["value"]["target_pointer_size"] != size):
            raise ValueError(f"invalid {target} byte sum extraction")
        for ty in widths:
            name = f"bytes_sum_{ty}_copy"
            bindings = folder / f"{target}-{ty}.json"
            bindings.write_text(json.dumps({"exports": {name: "sum"}, "imports": {}, "export_only": [name]}))
            output = bindings.with_suffix(".mjs")
            subprocess.run([emitter, llbc, output, bindings], cwd=ROOT, env=env, check=True)
    # Both wasm widths must reach exactly the program used by word_step.
    for suffix in (".mjs", ".d.mts"):
        if (folder / f"wasm-u32{suffix}").read_bytes() != (folder / f"wasm-usize{suffix}").read_bytes():
            raise ValueError(f"wasm32 byte sum artifacts diverged for {suffix}")
    module = (folder / "wasm-u8.mjs").read_bytes()
    if module.count(b"> 255)") != 1:
        raise ValueError("expected a unique checked u8 overflow limit")
    (folder / "changed.mjs").write_bytes(module.replace(b"> 255)", b"> 254)"))


def check(folder, stage, env):
    command = ["lean", "-j1", "-M3072", "-DElab.async=false", "-DwarningAsError=true"]
    lean_env = dict(env, LEAN_PATH=str(stage or folder))
    if stage is None:
        # Standalone runs only need the parser and its quotation tactic.
        (folder / "JsCore").mkdir()
        for module in ("JsCore", "JsCoreParse", "JsCore/Reflect"):
            subprocess.run([*command, f"--root={ROOT / 'proof'}", "-o", folder / f"{module}.olean",
                            ROOT / f"proof/{module}.lean"], cwd=ROOT, env=lean_env, check=True)
    proof = folder / "ByteSum.lean"
    copyfile(ROOT / "tools/fixtures/ByteSum.lean", proof)
    result = subprocess.run([*command, f"--root={folder}", proof], cwd=ROOT, env=lean_env,
                            capture_output=True, text=True)
    expected = [f"'ByteSum.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in CLAIMS]
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise AssertionError(f"unexpected byte sum proof results\n{result.stdout}\n{result.stderr}")
    print(result.stdout, end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--emitter", type=Path, default=ROOT / "target/compact-scanner/debug/llbc-emit-js")
    parser.add_argument("--stage", type=Path, help="JsCore directory prepared by tools/build.sh")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    env = extraction_env(bundle)
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp).resolve()
        emit(bundle, args.emitter.resolve(), env, folder)
        check(folder, args.stage.resolve() if args.stage else None, env)


if __name__ == "__main__":
    main()
