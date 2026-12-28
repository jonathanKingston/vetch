#!/usr/bin/env python3
"""Compare this repository's Rust/Charon/Aeneas/Lean pins with upstream Aeneas.

The Rust nightly is not ours to choose: Charon links against rustc internals
(`rustc-dev`), so the nightly must be exactly the one the pinned Charon was
built for. A toolchain update therefore means moving to a newer Aeneas release
bundle, which brings its own Charon commit, Rust nightly and Lean version, and
usually a new LLBC JSON format that the emitter checks for explicitly.

This script reads the pins from the tree, looks up the newest Aeneas release
and what it pins, and prints a Markdown report. Exit status: 0 when the pins
match the newest release or --apply succeeded, 10 when an update is available
in report-only mode, 1 on error.

With --apply it also attempts the bump in the working tree: it downloads the
new Aeneas bundle to record its SHA-256, then replaces each old pin (Aeneas
tag, Charon commit and version, Rust nightly, Lean toolchain) with the new one
in source, scripts, proofs and docs. Recorded outputs (any `fixtures/`
directory and `*.json` files) are left alone: if the LLBC format changed, the
gate fails on them and a person regenerates them.

Usage: upstream_toolchain_watch.py [--aeneas-tag TAG] [--report PATH] [--apply]
Set GITHUB_TOKEN to raise the GitHub API rate limit.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import tomllib
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
API = "https://api.github.com/repos/AeneasVerif/aeneas/releases?per_page=20"
RAW = "https://raw.githubusercontent.com/AeneasVerif"
UPDATE_AVAILABLE = 10
SELF = Path("tools/upstream_toolchain_watch.py")


def fetch(url: str) -> str:
    request = urllib.request.Request(url, headers={"User-Agent": "toolchain-watch"})
    token = os.environ.get("GITHUB_TOKEN")
    if token and url.startswith("https://api.github.com/"):
        request.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(request, timeout=30) as response:
        return response.read().decode()


def local_pins() -> dict:
    toolchain = tomllib.loads((ROOT / "rust-toolchain.toml").read_text())
    setup = (ROOT / "tools/setup_ci.sh").read_text()
    build = (ROOT / "tools/build.sh").read_text()
    compilation = (ROOT / "emitter/src/compilation.rs").read_text()
    return {
        "aeneas": re.search(r"aeneas/releases/download/([^/]+)/", setup).group(1),
        "charon_commit": re.search(r"charon\" version\) != \*([0-9a-f]{40})\*", build).group(1),
        "charon_version": re.search(r'charon_version != "([^"]+)"', compilation).group(1),
        "rust": toolchain["toolchain"]["channel"],
        "lean": (ROOT / "lean-toolchain").read_text().strip(),
    }


def latest_aeneas_tag() -> str:
    releases = json.loads(fetch(API))
    tags = [r["tag_name"] for r in releases if not r.get("draft")]
    nightly = sorted(t for t in tags if t.startswith("nightly-"))
    if not nightly:
        raise SystemExit("no nightly Aeneas releases found")
    # Tags are nightly-YYYY.MM.DD-<sha>, so the lexical maximum is the newest.
    return nightly[-1]


def upstream_pins(tag: str) -> dict:
    charon_commit = [
        line.strip()
        for line in fetch(f"{RAW}/aeneas/{tag}/charon-pin").splitlines()
        if line.strip() and not line.startswith("#")
    ][-1]
    charon_toolchain = tomllib.loads(
        fetch(f"{RAW}/charon/{charon_commit}/charon/rust-toolchain"))
    charon_cargo = tomllib.loads(fetch(f"{RAW}/charon/{charon_commit}/charon/Cargo.toml"))
    return {
        "aeneas": tag,
        "charon_commit": charon_commit,
        "charon_version": charon_cargo["package"]["version"],
        "rust": charon_toolchain["toolchain"]["channel"],
        "lean": fetch(f"{RAW}/aeneas/{tag}/backends/lean/lean-toolchain").strip(),
    }


LABELS = {
    "aeneas": "Aeneas release bundle",
    "charon_commit": "Charon commit",
    "charon_version": "Charon version (LLBC format)",
    "rust": "Rust nightly (set by Charon)",
    "lean": "Lean toolchain",
}


def report(ours: dict, theirs: dict) -> str:
    rows = []
    for key, label in LABELS.items():
        mark = "same" if ours[key] == theirs[key] else "**differs**"
        rows.append(f"| {label} | `{ours[key]}` | `{theirs[key]}` | {mark} |")
    stale = ours != theirs
    lines = [
        "## Upstream Aeneas toolchain check",
        "",
        "| Input | Pinned here | Newest Aeneas release | |",
        "| --- | --- | --- | --- |",
        *rows,
        "",
    ]
    if not stale:
        lines.append("The pins match the newest Aeneas release. Nothing to do.")
        return "\n".join(lines) + "\n"
    lines += [
        "A newer Aeneas release is available. The Rust nightly, Charon, Aeneas and "
        "Lean move together: bump them in one change, never the nightly alone.",
        "",
        "The weekly watch attempts this bump automatically on the "
        "`automation/aeneas-toolchain-bump` PR (`--apply`) and lets the full gate "
        "decide. If that PR is green, review and merge it. If it fails, finish it by hand:",
        "",
        f"1. `tools/setup_ci.sh`: Aeneas release URL `{theirs['aeneas']}` and its SHA-256.",
        "2. `tools/build.sh`: the Charon commit and Aeneas version it checks.",
        f"3. `rust-toolchain.toml`: `{theirs['rust']}`; `lean-toolchain`: `{theirs['lean']}`.",
    ]
    if ours["charon_version"] != theirs["charon_version"]:
        lines.append(
            f"4. The LLBC format moved from Charon `{ours['charon_version']}` to "
            f"`{theirs['charon_version']}`. The emitter accepts only its pinned "
            "version (`emitter/src/compilation.rs`), so `emitter/src/llbc.rs` and "
            "the recorded fixtures and acceptance files need review and regeneration."
        )
    lines += ["", "The full pinned gate on the update PR decides whether it is safe."]
    return "\n".join(lines) + "\n"


BUNDLE = "https://github.com/AeneasVerif/aeneas/releases/download/{tag}/aeneas-linux-x86_64.tar.gz"
EDITABLE = {".rs", ".mjs", ".py", ".sh", ".lean", ".toml", ".md"}
EDITABLE_NAMES = {"lean-toolchain"}


def bundle_digest(tag: str) -> str:
    digest = hashlib.sha256()
    request = urllib.request.Request(BUNDLE.format(tag=tag), headers={"User-Agent": "toolchain-watch"})
    with urllib.request.urlopen(request, timeout=300) as response:
        while chunk := response.read(1 << 20):
            digest.update(chunk)
    return digest.hexdigest()


def editable_files() -> list[Path]:
    tracked = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, check=True,
                             capture_output=True, text=True).stdout.split("\0")
    files = []
    for name in filter(None, tracked):
        path = Path(name)
        if "fixtures" in path.parts or path.parts[0] == ".github" or path == SELF:
            continue
        if path.suffix in EDITABLE or path.name in EDITABLE_NAMES:
            files.append(ROOT / path)
    return files


def apply_bump(ours: dict, theirs: dict) -> list[str]:
    """Replace every old pin with the new one; return the files changed."""
    setup = ROOT / "tools/setup_ci.sh"
    old_digest = re.search(
        rf"{re.escape(ours['aeneas'])}/aeneas-linux-x86_64\.tar\.gz \\\n\s+([0-9a-f]{{64}})",
        setup.read_text()).group(1)
    replacements = [(re.compile(re.escape(old_digest)), bundle_digest(theirs["aeneas"]))]
    for key in LABELS:
        if ours[key] == theirs[key]:
            continue
        # Version-like pins must not match inside a longer number (0.1.336 vs 0.1.3361).
        replacements.append((re.compile(rf"(?<![\w.]){re.escape(ours[key])}(?![\w])"), theirs[key]))
    changed = []
    for path in editable_files():
        try:
            text = path.read_text()
        except UnicodeDecodeError:
            continue
        new = text
        for pattern, value in replacements:
            new = pattern.sub(value, new)
        if new != text:
            path.write_text(new)
            changed.append(str(path.relative_to(ROOT)))
    return changed


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--aeneas-tag", help="compare with this release instead of the newest")
    parser.add_argument("--report", type=Path, help="also write the Markdown report here")
    parser.add_argument("--apply", action="store_true", help="attempt the bump in the working tree")
    args = parser.parse_args()
    ours = local_pins()
    theirs = upstream_pins(args.aeneas_tag or latest_aeneas_tag())
    text = report(ours, theirs)
    sys.stdout.write(text)
    if args.report:
        args.report.write_text(text)
    if args.apply and ours != theirs:
        changed = apply_bump(ours, theirs)
        if local_pins() != theirs:
            raise SystemExit("toolchain pins do not match after --apply")
        sys.stderr.write("Updated:\n" + "".join(f"  {name}\n" for name in changed))
        return 0
    return 0 if ours == theirs else UPDATE_AVAILABLE


if __name__ == "__main__":
    sys.exit(main())
