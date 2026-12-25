"""Check-only installer rehearsal. No write to dist or change to JS_BACKEND.

Usage: python3 tools/test_scanner_selection.py /absolute/path/to/fresh-replay

Run after a trusted test_compact_scanner.mjs replay and Chromium validation,
from the same checkout. Use physical paths for the replay on macOS (pwd -P).
A digest supplied by a package is not a trust root. Use only the verified byte
map returned by select(), never reopen the paths.
"""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from verify import SCANNER_PUBLISHED
from verify_compact_scanner import ROOT, ROUTES, stage_browser

PAIR = ("scanner.mjs", "scanner.d.mts")
PINS = {PAIR[0]: ROUTES["llbc"][2],
        PAIR[1]: "bc2d13f66da3fa2db73b08fc9534a995baf74523fb9e3a7603bd119228d2b881"}


def digest(data):
    return sha256(data).hexdigest()


def stage(replay, revision, output):
    """Run after both proofs and browser checks, retaining their exact receipt."""
    proof = (replay / "report.json").read_bytes()
    report = json.loads(proof)
    with TemporaryDirectory() as folder:
        site = Path(folder)
        stage_browser(replay, site, revision, SCANNER_PUBLISHED)
        source = site / ROUTES["llbc"][0]
        files = {name: (source / name).read_bytes() for name in PAIR}
        parity = (source / "report.json").read_bytes()
    if (replay / "report.json").read_bytes() != proof:
        raise ValueError("replay changed while staging")
    if digest(parity) != report["artifacts"]["parity-llbc/report.json"]["sha256"]:
        raise ValueError("wrong parity receipt")
    output.mkdir()
    for name, data in files.items():
        (output / name).write_bytes(data)
    (output / "parity.json").write_bytes(parity)
    (output / "proof.json").write_bytes(proof)
    return digest(proof)


def select(output, revision, expected_proof):
    raw = (output / "proof.json").read_bytes()
    if digest(raw) != expected_proof:
        raise ValueError("wrong proof attempt")
    report = json.loads(raw)
    if (report["complete"] is not True or report["compilerRevision"] != revision
            or report["proofRevision"] != revision):
        raise ValueError("stale or incomplete proof")
    parity = (output / "parity.json").read_bytes()
    if digest(parity) != report["artifacts"]["parity-llbc/report.json"]["sha256"]:
        raise ValueError("wrong parity receipt")
    receipt = json.loads(parity)
    if (receipt != report["routes"]["llbc"]["parity"]
            or receipt["complete"] is not True or receipt["frontend"] != "llbc"):
        raise ValueError("incomplete or wrong scanner route")
    files = {name: (output / name).read_bytes() for name in PAIR}
    for name, data in files.items():
        key = name.replace("scanner.", "scanner-llbc.")
        if not (digest(data) == PINS[name] == receipt["publishedFiles"][name]
                == report["artifacts"][key]["sha256"]):
            raise ValueError("changed scanner pair: " + name)
    return files


def refused(output, revision, trusted):
    try:
        select(output, revision, trusted)
    except (ValueError, FileNotFoundError):
        return
    raise AssertionError("accepted mismatched scanner")


def rehearsal(replay):
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    with TemporaryDirectory() as folder:
        output = Path(folder) / "compact-llbc"
        trusted = stage(replay, revision, output)
        verified = select(output, revision, trusted)
        refused(output, "0" * 40, trusted)
        refused(output, revision, "0" * 64)
        for name in (*PAIR, "parity.json", "proof.json"):
            path = output / name
            data = path.read_bytes()
            path.write_bytes(data + b" ")
            refused(output, revision, trusted)
            path.unlink()
            refused(output, revision, trusted)
            path.write_bytes(data)
        for name in PAIR:
            path = output / name
            path.write_bytes((replay / name.replace("scanner.", "scanner-aeneas.")).read_bytes())
            refused(output, revision, trusted)
            path.write_bytes(verified[name])
        if select(output, revision, trusted) != verified:
            raise AssertionError("restored pair changed")
        print("Compact LLBC selection passed; 12 stale, changed, missing or mixed inputs refused.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: test_scanner_selection.py FRESH_REPLAY_DIR")
    rehearsal(Path(sys.argv[1]).resolve())
