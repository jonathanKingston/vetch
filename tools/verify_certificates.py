"""Build the checker incrementally, then run fresh diagnostics or kernel certification."""
from pathlib import Path
import sys
import tempfile

import certify_aeneas_units as units
from lean_checker import build_checker
from toolchain_preflight import extraction_env
from validation_timing import TIMINGS

FIXTURES = tuple(fixture[0] for fixture in units.GROUPS)
SELECTORS = set(FIXTURES) | {f"{f[0]}.{fn}" for f in units.GROUPS for fn in f[4]}

# Diagnostic preflight interprets the checker directly. Lake follows all
# transitive dependencies of these roots, including Aeneas.
PREFLIGHT_ROOTS = ("ExportAeneasScalar", "JsCoreParse", "AeneasJsCoreCheck", "ValidateAeneasJsMain")

# Direct imports of the exporter, its generated artifacts and the generated
# certificates. Lake follows all transitive dependencies, including Aeneas.
CHECKER_ROOTS = (
    "ExportAeneasScalar", "AeneasEncoding", "AeneasFunctionalLoops",
    "AeneasPrivateDecoders", "AeneasFrontRemoval", "JsCoreDecide",
    "JsCoreParse", "JsCore.Reflect", "JsCoreRecordReturn", "JsCoreFlagged", "JsCoreText",
    "AeneasJsCoreCheck", "AeneasJsCoreFields", "AeneasJsCorePaths", "AeneasJsCoreMaps",
)


def checker_roots(selectors, preflight):
    fixtures = units.selected_fixtures(selectors)
    core = (*PREFLIGHT_ROOTS, *units.preflight_imports(fixtures)) if preflight else CHECKER_ROOTS
    if not preflight:
        names = {f[0] for f in fixtures}
        if "VecSort" in names:
            core = (*core, "AeneasSortJs")
        if "MutString" in names:
            core = (*core, "AeneasJsCoreCells")
    elif any(f[0] == "VecSort" for f in fixtures):
        core = (*core, "AeneasSort")
    methods = {fn for name, _, _, _, names, *_ in fixtures if name == "WordNegation" for fn in names}
    if "checked_neg_i32" in methods:
        core = (*core, "AeneasCheckedNeg")
    if methods - {"checked_neg_i32"}:
        core = (*core, "AeneasWrappingNeg")
    return core


def check(root, bundle, selected, jobs, *, preflight=False):
    selectors = list(dict.fromkeys(selected or FIXTURES))
    env = dict(extraction_env(bundle, aeneas=True), LEAN_NUM_THREADS=str(jobs),
               VETCH_AENEAS_FIXTURE_WORKERS=str(jobs),
               MATHLIB_NO_CACHE_ON_UPDATE="1")
    env.pop("LEAN_PATH", None)
    roots = checker_roots(selectors, preflight)
    with build_checker(root, bundle, env, roots) as project:
        certify(root, bundle, selectors, env, project, preflight=preflight)


def certify(root, bundle, selectors, env, project, *, preflight=False):
    if preflight and "VETCH_AENEAS_FIXTURE_MANIFEST" in env:
        raise SystemExit("preflight cannot produce a certification manifest")

    def run(command):
        TIMINGS.run(command, cwd=root, env=env, check=True)

    fixtures = {name.partition(".")[0] for name in selectors}
    compact = root / "target/compact-scanner"
    build = ["cargo", "build", "--locked", "--manifest-path", "emitter/Cargo.toml",
             "--target-dir", compact, "--features", "backend-js/compact-control"]
    if units.DEFAULT_GROUPS.intersection(fixtures):
        build.extend(["--bin", "llbc-emit-js"])
    if fixtures - units.DEFAULT_GROUPS:
        build.extend(["--bin", "scalar-unit-emit"])
    run(build)
    # The checker lock covers the freshly rehashed preflight driver. Source
    # artifacts, JavaScript, controls and kernel verdicts never persist here.
    driver = project / ".lake/build/lib/lean/ValidateAeneasJsMain.olean"
    with tempfile.TemporaryDirectory(dir=root / "target") as folder:
        out = Path(folder)
        run(["lake", "--dir", project, "--keep-toolchain", "env", sys.executable,
             root / "tools/certify_aeneas_units.py",
             root, bundle, out / "units", compact / "debug/scalar-unit-emit",
             compact / "debug/llbc-emit-js", *(["--preflight", "--lake-driver", driver] if preflight else []),
             "--only", ",".join(selectors)])
