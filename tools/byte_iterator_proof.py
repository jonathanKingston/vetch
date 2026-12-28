"""Run a fresh proof of an operation on a shared byte iterator."""

import argparse
import os
from pathlib import Path
from shutil import copyfile
import subprocess
import tempfile

from toolchain_preflight import extraction_env


ROOT = Path(__file__).resolve().parents[1]


def check(folder, stage, env, namespace, claims, modules):
    command = ["lean", "-j1", "-M3072", "-DElab.async=false", "-DwarningAsError=true"]
    lean_env = dict(env, LEAN_PATH=str(folder) + (os.pathsep + str(stage) if stage else ""))
    if stage is None:
        # The full build has just compiled the parser. A standalone run needs its own copy.
        (folder / "JsCore").mkdir()
        modules = ("JsCore", "JsCoreParse", "JsCore/Reflect", *modules)
    for module in modules:
        subprocess.run([*command, f"--root={ROOT / 'proof'}", "-o", folder / f"{module}.olean",
                        ROOT / f"proof/{module}.lean"], cwd=ROOT, env=lean_env, check=True)
    proof = folder / f"{namespace}.lean"
    copyfile(ROOT / "tools/fixtures" / proof.name, proof)
    result = subprocess.run([*command, f"--root={folder}", proof], cwd=ROOT, env=lean_env,
                            capture_output=True, text=True)
    expected = [f"'{namespace}.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in claims]
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise AssertionError(f"unexpected {namespace} proof results\n{result.stdout}\n{result.stderr}")
    print(result.stdout, end="")


def run(emit, namespace, claims, description, *, modules=()):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--emitter", type=Path, default=ROOT / "target/compact-scanner/debug/llbc-emit-js")
    parser.add_argument("--stage", type=Path, help="JsCore directory prepared by tools/build.sh")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    env = extraction_env(bundle)
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp).resolve()
        emit(bundle, args.emitter.resolve(), env, folder)
        check(folder, args.stage.resolve() if args.stage else None, env, namespace, claims, modules)
