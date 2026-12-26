"""Exercise the shared installer's publication step in a temporary test site."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from install_backend import REFERENCE, publish, required


def main(site, dist, oracle, backend):
    if backend not in ("shared", "legacy"):
        raise ValueError("unexpected counter profile")
    pair = ("counter.mjs", "counter.d.mts")
    reference = {file: required(oracle / file) for file in pair}
    files = {file: required(dist / file) for file in ("host.mjs", "scalar.mjs")}
    source = dist if backend == "shared" else oracle
    files.update({file: required(source / file) for file in pair})
    publish(site, ((site / "dist", files), (site / REFERENCE, reference)))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:4]), sys.argv[4])
