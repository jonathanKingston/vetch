"""Check the splice, then deliberately damage comparisons and scanner evidence."""
import copy
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
from unittest.mock import patch

import core
import transfer as t


def reject(action):
    try:
        action()
    except ValueError as error:
        print("Rejected", error)
        return
    raise AssertionError("accepted damaged comparison")


def audit():
    build = core.render("build.sh")
    verify = core.render("verify.py")
    moved = [row for spans in core.MOVES.values() for row in spans]
    assert len(moved) == len(set(x[3] for x in moved)) == 5
    for _, _, lane, marker in moved:
        assert marker not in build + verify
        paths = {"cli": ["cli.sh", "browser.py"], "scanner": ["../scanner_shadow/scanner.sh"],
                 "fixtures": ["fixtures.py"]}[lane]
        scripts = "".join((Path(__file__).parent / path).read_text() for path in paths)
        assert scripts.count(marker.removesuffix(".py")) == 1, marker
    for script in ("verify_aeneas_todo_clean", "verify_aeneas_ordered", "verify_aeneas_named",
                   "verify_aeneas_revised_source", "aeneas_loop_export"):
        assert build.count("/" + script + ".mjs") == 1
    assert verify.count("verify_compact_scanner(") == 1
    for function in ("verify_shared_todo_browser", "verify_revised_todo_browser"):
        assert verify.count(function + "(args.chrome,") == 2
    with patch.dict(core.PINS, {"verify.py": "unsafe"}):
        reject(lambda: core.render("verify.py"))


def compare():
    # Synthetic data exercises only the portable comparison and never certifies a lane.
    outputs = t.scanner.OUTPUTS
    row = {"scanner": {"outputs": outputs}, "fixtures": {"manifest": "stable"},
           "cli": {"portable": {"compact/" + k: v for k, v in t.lanes.SCANNERS.items()}},
           "todo": {"portable": {"compact/replay/" + k: v for k, v in t.lanes.SCANNERS.items()}}}
    row["todo"]["portable"]["scanner.mjs"] = outputs["scanner.mjs"]
    rows = {mode: copy.deepcopy(row) for mode in t.MODES}
    t.agree(rows)
    for lane in t.LANES:
        bad = copy.deepcopy(rows)
        del bad["serial"][lane]
        reject(lambda: t.agree(bad))
        bad = copy.deepcopy(rows)
        bad["parallel"][lane]["extra"] = "wrong"
        reject(lambda: t.agree(bad))
    for mode in t.MODES:
        rows[mode]["cli"]["portable"]["compact/scanner-aeneas.mjs"] = "wrong"
    reject(lambda: t.agree(rows))


def scanner_controls(source, mode):
    with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, PILOT_MODE=mode):
        base = Path(tmp).resolve()
        lane = shutil.copytree(source, base / "scanner")
        check = lambda: t.verify("scanner", lane)
        check()
        reject(lambda: t.join(base))
        for key, value in (("GITHUB_RUN_ATTEMPT", str(int(os.environ["GITHUB_RUN_ATTEMPT"]) + 1)),
                           ("GITHUB_SHA", "0" * 40),
                           ("PILOT_MODE", "serial" if mode == "parallel" else "parallel")):
            with patch.dict(os.environ, {key: value}):
                reject(check)
        stamp = lane / "receipt.json"
        old = stamp.read_bytes()
        for key in ("tree", "run", "bundle", "passed"):
            stamp.write_text(json.dumps(dict(json.loads(old), **{key: "bad"}), sort_keys=True) + "\n")
            reject(check)
        stamp.write_bytes(old)
        for path in lane.iterdir():
            data = path.read_bytes()
            path.write_bytes(data + b" ")
            reject(check)
            path.write_bytes(data)
        check()


if __name__ == "__main__":
    audit()
    compare()
    if len(sys.argv) == 3:
        scanner_controls(Path(sys.argv[1]), sys.argv[2])
    else:
        root = Path(sys.argv[1])
        for mode in t.MODES:
            scanner_controls(root / f"four-{os.environ['GITHUB_RUN_ID']}-{os.environ['GITHUB_RUN_ATTEMPT']}-{mode}-scanner", mode)
    print("Stage audit and comparison controls passed")
