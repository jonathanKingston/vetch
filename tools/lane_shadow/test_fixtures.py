"""Negative controls on disposable evidence through fixtures.py join."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ENTRY = Path("tools/lane_shadow/fixtures.py")


def check(stage, failure=None, **env):
    result = subprocess.run([sys.executable, "-B", ENTRY, "join", stage],
                            env=dict(os.environ, **env), text=True, capture_output=True)
    if failure is None:
        result.check_returncode()
        print(result.stdout.strip())
    elif result.returncode == 0 or failure not in result.stderr:
        raise AssertionError(f"expected rejection {failure!r}, got {result.returncode} {result.stderr}")
    else:
        print("Rejected", failure)


def test(source, stage):
    check(source)
    original = (source / "receipt.json").read_bytes()
    body = json.loads(original)
    for key in body["evidence"]:
        dest = stage / key
        dest.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(source / key, dest)
    receipt = stage / "receipt.json"
    check(stage, "missing or mismatched receipt")
    receipt.write_bytes(original)
    check(stage)
    check(stage, "wrong checkout", GITHUB_SHA="0" * 40)
    check(stage, "missing or mismatched receipt", GITHUB_RUN_ATTEMPT=str(body["attempt"] + 1))
    for field in ("sha", "tree", "sources", "harness", "run", "bundle", "workers", "lane"):
        receipt.write_text(json.dumps(dict(body, **{field: "bad"}), sort_keys=True, separators=(",", ":")))
        check(stage, "missing or mismatched receipt")
    receipt.write_bytes(original)
    manifest = stage / "aeneas-fixture-manifest.json"
    before = manifest.read_bytes()
    for key in ("exports", "mutations"):
        rows = json.loads(before)
        rows[0][key][-1] = rows[0][key][0]
        manifest.write_text(json.dumps(rows, indent=2) + "\n")
        check(stage, "changed certification or refusal inventory")
    manifest.write_bytes(before)
    loops = stage / "aeneas-units/Loops"
    proof = loops / "accepted-rotate.lean"
    positive = proof.read_bytes()
    proof.unlink()
    check(stage, str(proof))
    proof.symlink_to(source / proof.relative_to(stage))
    check(stage, str(proof))
    proof.unlink()
    proof.write_bytes(positive + b" ")
    check(stage, "missing or mismatched receipt")
    proof.write_bytes(positive)
    extra = loops / "accepted-extra.lean"
    extra.write_bytes(positive)
    check(stage, "wrong certificate or refusal files")
    extra.unlink()
    neg = loops / "rotate.negatives"
    before = neg.read_bytes()
    neg.write_bytes(before[:-1])
    check(stage, "wrong negative evidence")
    neg.write_bytes(before)
    check(stage)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        test(Path(sys.argv[1]).resolve(), Path(directory).resolve())
