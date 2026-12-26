"""Compare the two real setup commands with fresh install roots on each trial."""
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time


def run(*args, **kwargs):
    return subprocess.run(args, check=True, **kwargs)


def measure(mode, tier):
    if mode == "overlap":
        run("git", "apply", ".github/benchmarks/setup-overlap.patch")
    try:
        with tempfile.TemporaryDirectory(dir=os.environ["RUNNER_TEMP"]) as temp:
            root = Path(temp)
            env = dict(os.environ, RUSTUP_HOME=str(root / "rustup"))
            run("rustup", "set", "auto-self-update", "disable", env=env)
            # Only pinned downloads are shared. setup_ci verifies every digest.
            (root / "downloads").symlink_to(archives, target_is_directory=True)
            flags = ["--quick"] if tier == "quick" else []
            start = time.monotonic()
            run("bash", "tools/setup_ci.sh", *flags, str(root), env=env)
            elapsed = time.monotonic() - start
            checks = """
                set -euo pipefail
                source "$1/env.sh"
                rustc -Vv
                cargo --version
                rustup component list --installed
                rustup target list --installed
                lean --version
                lake --version
                if [[ $2 == full ]]; then
                    "$AENEAS_DIR/charon" version
                    "$AENEAS_DIR/aeneas" -version
                    "$CHROME" --version
                fi
            """
            versions = run("bash", "-c", checks, "check", str(root), tier,
                           env=env, stdout=subprocess.PIPE, text=True).stdout
            print(f"{tier} {mode}: {elapsed:.3f}s\n{versions}", flush=True)
            return elapsed, versions
    finally:
        if mode == "overlap":
            run("git", "apply", "--reverse", ".github/benchmarks/setup-overlap.patch")


if __name__ == "__main__":
    tier, first = sys.argv[1:]
    archives = Path(os.environ["RUNNER_TEMP"]) / "compiler-toolchains" / "downloads"
    archives.mkdir(parents=True, exist_ok=True)
    order = ["serial", "overlap"]
    if first == "overlap":
        order.reverse()
    results = {mode: measure(mode, tier) for mode in order}
    run("git", "diff", "--exit-code", "--", "tools/setup_ci.sh")
    serial, reference = results["serial"]
    overlap, candidate = results["overlap"]
    if reference != candidate:
        raise SystemExit("Installed tool versions or Rust components differ")
    summary = (f"{tier}, {first} first, archive hit={os.environ['ARCHIVE_HIT'] or 'false'}"
               f" | serial {serial:.3f}s | overlap {overlap:.3f}s | saved {serial-overlap:.3f}s")
    print(summary)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
        print(summary, file=out)
