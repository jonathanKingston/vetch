"""Collect and compare current-attempt evidence without executing artifact code."""
import argparse
import json
import os
from pathlib import Path
import platform
import shutil
from unittest.mock import patch

import fixtures
import lanes
import scanner_shadow as scanner
from scanner_shadow import require

LANES = ("scanner", "todo", "cli", "fixtures")
MODES = ("serial", "parallel")
INVENTORY = {
    "todo": "3fcf634ab4e41499cee93961ea587a76573e807307daf4d5802c83dec11189b2",
    "cli": "6d1180b0a1610ae285e8c445e6497acfd1e3fa3e4802267531d5e63f97ce5608",
}
CHROME = {
    "Linux": "64887dbeca3bc2230fa0ec57d20b0a4f2eb9ce039a432a3814270588a3ebc562",
    "Darwin": "1671bf74f9d78a4b3a4f1c1d3f33fb5ed30220535656a7db07a845389322f8dd",
}


def expected(lane):
    if lane == "fixtures":
        return fixtures.expected_inputs()
    base = scanner.identity()
    if lane == "scanner":
        return base
    del base["outputs"]
    original = Path("tools/fixtures/original-todo-revision").read_text().strip()
    return dict(base, lane=lane, browser=CHROME[platform.system()], original=original)


def verify(lane, root, strict=True):
    require(not root.is_symlink() and root.is_dir(), "missing lane")
    want = expected(lane)
    if lane == "scanner":
        scanner.join(root, want)
        return {*scanner.OUTPUTS, "scanner.log", "receipt.json"}
    receipt = root / "receipt.json"
    require(receipt.is_file() and not receipt.is_symlink(), "missing receipt")
    files = sorted(json.loads(receipt.read_bytes())["evidence"])
    if lane in INVENTORY:
        require(lanes.fingerprint(files) == INVENTORY[lane], "unexpected inventory")
    names = {*files, "receipt.json"}
    if strict:
        actual = set()
        for path in root.rglob("*"):
            require(not path.is_symlink(), "indirect evidence")
            if not path.is_dir():
                require(path.is_file(), "nonregular evidence")
                actual.add(path.relative_to(root).as_posix())
        require(actual == names, "extra or missing evidence")
    if lane == "fixtures":
        fixtures.join(root, want)
    else:
        lanes.join(root, want)
    if lane == "todo":
        report = json.loads((root / "compact/replay/report.json").read_bytes())
        legacy = [value for key, value in report["inputs"].items() if key.endswith("/dist/scanner.mjs")]
        require(legacy == [scanner.OUTPUTS["scanner.mjs"]], "wrong scanner input")
    return names


def export(lane, stage, dest):
    names = verify(lane, stage, strict=False)
    dest.mkdir()
    for name in sorted(names):
        output = dest / name
        output.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(stage / name, output)
    verify(lane, dest)


def semantic(lane, root):
    # Full receipt already verified. Compare portable proof results, never clocks,
    # absolute paths, host-specific object code, PIDs or logs between runners.
    receipt = json.loads((root / "receipt.json").read_bytes())
    stable = {k: v for k, v in receipt.items() if k not in {"log", "mode", "evidence"}}
    if lane == "scanner":
        return stable
    files = receipt["evidence"]
    if lane == "fixtures":
        keep = [k for k in files if k.endswith((".mjs", ".manifest.json", ".negatives"))
                or "/accepted-" in k or k == "aeneas-fixture-manifest.json"]
    elif lane == "todo":
        keep = [k for k in files if k.endswith((".mjs", ".d.mts"))]
        stages = json.loads((root / "timings.json").read_bytes())["records"]
        stable["stages"] = [x["name"] for x in stages if not x["name"].startswith("command:")]
        stable["checks"] = json.loads((root / "proof/report.json").read_bytes())["checks"]
    else:
        keep = [k for k in files if k.endswith((".mjs", ".d.mts")) or k == "cli/package-proof/report.json"]
        for name in ("audit", "equivalence"):
            stable[name] = json.loads((root / "cli" / name / "report.json").read_bytes())["summary"]
    stable["portable"] = {k: files[k] for k in keep}
    stable["inventory"] = sorted(files)
    return stable


def agree(rows):
    require(set(rows) == set(MODES), "missing comparison")
    for mode in MODES:
        require(set(rows[mode]) == set(LANES), "incomplete comparison")
        core = rows[mode]["todo"]["portable"]
        cli = rows[mode]["cli"]["portable"]
        for file in lanes.SCANNERS:
            require(cli["compact/" + file] == core["compact/replay/" + file], "CLI input differs from replay")
        require(core["scanner.mjs"] == rows[mode]["scanner"]["outputs"]["scanner.mjs"], "scanner mismatch")
    for lane in LANES:
        require(rows["serial"][lane] == rows["parallel"][lane], "different results for " + lane)


def join(root):
    rows = {}
    with patch.dict(os.environ, PILOT_MODE="serial"):
        base = scanner.identity()
    prefix = f"four-{base['run']}-{base['attempt']}-"
    require({p.name for p in root.iterdir()} ==
            {prefix + mode + "-" + lane for mode in MODES for lane in LANES}, "wrong set of producers")
    for mode in MODES:
        rows[mode] = {}
        with patch.dict(os.environ, PILOT_MODE=mode):
            for lane in LANES:
                folder = root / (prefix + mode + "-" + lane)
                files = verify(lane, folder)
                rows[mode][lane] = semantic(lane, folder)
                print(mode, lane, len(files), scanner.digest(folder / "receipt.json"))
    agree(rows)
    print("Matched", base["sha"], base["tree"], base["run"], base["attempt"], lanes.fingerprint(rows["serial"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    modes = parser.add_subparsers(dest="mode", required=True)
    package = modes.add_parser("export")
    package.add_argument("lane", choices=LANES)
    package.add_argument("stage", type=Path)
    package.add_argument("dest", type=Path)
    modes.add_parser("join").add_argument("root", type=Path)
    args = parser.parse_args()
    if args.mode == "export":
        export(args.lane, args.stage.resolve(), args.dest.resolve())
    else:
        join(args.root.resolve())
