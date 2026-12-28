"""Shared local Lake project. Cache dependencies, never certificate verdicts."""
from contextlib import contextmanager
import fcntl
from hashlib import sha256
import json

from toolchain_preflight import local_pins, probe_lean
from validation_timing import TIMINGS


def checker_project(root, bundle):
    """Use the bundle's pinned package directory, never the full build's stage."""
    backend = bundle / "backends/lean"
    if (root / "lean-toolchain").read_bytes().strip() != (backend / "lean-toolchain").read_bytes().strip():
        raise SystemExit("Lean toolchain mismatch between this checkout and Aeneas")
    proof = root / "proof"
    config = f"""name = "vetchDev"
srcDir = {json.dumps(str(proof), ensure_ascii=False)}
moreLeanArgs = ["-DwarningAsError=true"]
packagesDir = {json.dumps(str(backend / ".lake/packages"), ensure_ascii=False)}
[[require]]
name = "aeneas"
path = {json.dumps(str(backend), ensure_ascii=False)}
[[lean_lib]]
name = "Vetch"
roots = {json.dumps(sorted(source.stem for source in proof.glob("*.lean")), ensure_ascii=False)}
"""
    # A different release, checkout or set of roots needs a new Lake manifest.
    digest = sha256(config.encode() + (backend / "lake-manifest.json").read_bytes()).hexdigest()
    project = root / "target/fixture-checker" / digest[:20]
    project.mkdir(parents=True, exist_ok=True)
    path = project / "lakefile.toml"
    if not path.exists() or path.read_text() != config:
        path.write_text(config)
    return project


@contextmanager
def build_checker(root, bundle, env, modules):
    """Hold the lock until every consumer has finished importing the libraries."""
    version = local_pins()["lean"].split(":v")[1]
    if any(probe_lean(tool) != version for tool in ("lean", "lake")):
        raise SystemExit(f"Expected Lean and Lake to use Lean {version}")

    # Lake may replace oleans during a rebuild. A second batch must not
    # rebuild in place while the first still imports these checker modules.
    cache = root / "target/fixture-checker"
    cache.mkdir(parents=True, exist_ok=True)
    with (cache / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        project = checker_project(root, bundle)
        lake = ["lake", "--dir", project, "--no-cache", "--rehash", "--keep-toolchain"]
        build_env = dict(env, MATHLIB_NO_CACHE_ON_UPDATE="1")
        build_env.pop("LEAN_PATH", None)
        build_env.setdefault("LEAN_NUM_THREADS", "2")
        TIMINGS.run([*lake, "--quiet", "build", *[f"+{m}:olean" for m in modules]],
                    cwd=root, env=build_env, check=True)
        yield project
