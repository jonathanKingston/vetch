"""Choose when a PR or main push needs only the browser proof area.

See docs/ci.md, "Proof areas". The pinned full gate (tools/verify.py) checks every
proof in one ~2-hour pipeline. A proof area is a group of proofs and their
checkers that can be built and checked on its own in minutes. A pull request
whose every non-documentation change belongs to proof areas runs only those
areas; anything else (the emitter, crates, build scripts, CI itself, any file
no area claims) still runs the full gate. Main pushes require a forward Git
range ending at the checkout and may not change the area runner itself.

A file belongs to an area only if:
- the area lists it in AREAS below;
- for a Lean file, every proof that imports it (directly or not) is also in
  the area, so the area rechecks everything a change can break;
- no other non-documentation file mentions it, except the area's own files,
  its script and the mentions listed in `comments` (checked by
  tools/test_validation_tooling.py, so a new consumer elsewhere fails CI
  until it is added to the area or the file leaves it).

Usage: python3 tools/ci_areas.py EVENT BASE HEAD
Prints `full` or `browser-proofs`. For a push, BASE and HEAD are before/after.
"""
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

# Each area: the files it owns, the script that checks them
# (`<script> standalone` in CI, `<script> check <dir>` from tools/build.sh), and
# files that may mention its files in comments only.
AREAS = {
    "browser-proofs": {
        "script": "tools/proof_areas/browser-proofs.sh",
        "files": [
            "proof/BrowserRuntime.lean",
            "proof/BrowserRuntimeSound.lean",
            "proof/BrowserGuardsSound.lean",
            "proof/BrowserStorage.lean",
            "tools/browser_runtime_diff.mjs",
            "tools/test_browser_runtime_mutants.py",
            "tools/browser_guards_diff.mjs",
            "tools/test_browser_guards_mutants.py",
            "tools/browser_storage_diff.mjs",
        ],
        "comments": [
            "proof/BrowserBoundary.lean",
            "proof/BrowserGuards.lean",
            "proof/BrowserJson.lean",
        ],
    },
}

def is_docs(path):
    """Mirror of is_docs in tools/ci_classify.sh."""
    if path.startswith("crates/"):
        return False
    return path.endswith((".md", ".png", ".jpg", ".svg"))


def read_imports(files):
    """Use the pinned Lean parser, not a regex over the import grammar."""
    paths = [str(path.resolve()) for path in files]
    if not paths:
        return []
    result = subprocess.run(
        ["lean", "-DwarningAsError=true", "--run",
         str(ROOT / "tools/proof_areas/read_imports.lean"), *paths],
        cwd=ROOT, check=True, capture_output=True, text=True, timeout=60,
    )
    rows = json.loads(result.stdout)
    if not isinstance(rows, list) or len(rows) != len(paths) or not all(
        isinstance(row, list) and all(
            isinstance(pair, list) and len(pair) == 2 and
            all(isinstance(name, str) and name for name in pair) for pair in row
        )
        for row in rows
    ):
        raise ValueError("unexpected Lean import output")
    return rows


def lean_importers(root=ROOT):
    """Index all tracked Lean files, including nested and generated sources."""
    files = subprocess.run(
        ["git", "ls-files", "-z", "--", "*.lean"], cwd=root, check=True, capture_output=True,
    ).stdout.decode("utf-8").strip("\0").split("\0")
    files = [path for path in files if path]
    importers = {}
    for path, modules in zip(files, read_imports([root / path for path in files]), strict=True):
        for module, _ in modules:
            # Match by final module component. Name collisions are conservative:
            # all candidates gain the importer, which can only force full CI.
            importers.setdefault(module, set()).add(path)
    return importers


def dependents(path, importers):
    """Every Lean file that imports `path`, transitively."""
    seen, todo = set(), [Path(path).stem]
    while todo:
        for user in importers.get(todo.pop(), ()):
            if user not in seen:
                seen.add(user)
                todo.append(Path(user).stem)
    return seen


def area_of(path, importers, areas=AREAS):
    """The area owning `path`, or None if only the full gate covers it."""
    for name, area in areas.items():
        owned = set(area["files"]) | {area["script"]}
        if path not in owned:
            continue
        if path.endswith(".lean") and not dependents(path, importers) <= owned:
            return None
        return name
    return None


def select(paths, root=ROOT, areas=AREAS):
    """Return (full, sorted area names) for the changed paths."""
    paths = [path for path in paths if not is_docs(path)]
    if not paths:
        return False, []
    empty_graph = {}
    if any((root / path).is_symlink() or not (root / path).is_file() or
           area_of(path, empty_graph, areas) is None
           for path in paths):
        return True, []
    try:
        importers = lean_importers(root)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(f"Cannot establish complete Lean dependencies; running the full gate: {error}",
              file=sys.stderr)
        return True, []
    chosen = {area_of(path, importers, areas) for path in paths}
    return (True, []) if None in chosen else (False, sorted(chosen))


def workflow_plan(event, base, head, root=ROOT):
    zero = "0" * 40
    if event not in ("pull_request", "push") or not all(
        re.fullmatch(r"[0-9a-f]{40}", sha) and sha != zero for sha in (base, head)
    ):
        return "full"

    def git(*args):
        return subprocess.run(
            ["git", *args], cwd=root, check=True, capture_output=True, timeout=30,
        ).stdout

    try:
        if event == "push":
            # The area graph below is read from the actual pushed tree, not
            # from a stale checkout. A missing history or non-forward update
            # must not reduce verification, even when its diff appears narrow.
            if base == head or git("rev-parse", "--verify", "HEAD").decode().strip() != head:
                return "full"
            git("merge-base", "--is-ancestor", base, head)
            revs = (base, head)
        else:
            revs = (f"{base}...{head}",)
        changed = git("diff", "--no-renames", "--name-only", "-z", *revs, "--")
        paths = changed.decode("utf-8").strip("\0").split("\0")
    except (OSError, ValueError, subprocess.SubprocessError):
        return "full"
    if event == "push" and AREAS["browser-proofs"]["script"] in paths:
        return "full"
    full, areas = select(paths, root)
    return "browser-proofs" if not full and areas == ["browser-proofs"] else "full"


if __name__ == "__main__":
    print(workflow_plan(*sys.argv[1:]))
