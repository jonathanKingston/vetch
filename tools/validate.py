"""Focused development checks. The merge gate remains tools/verify.py plus CI checks."""
import argparse
from functools import partial
import os
from pathlib import Path
import re
import tempfile

from validation_timing import TIMINGS
import lean_models
import verify
import verify_syntax
import verify_async
import verify_certificates

ROOT = Path(__file__).resolve().parents[1]
CRATES = {
    "ast": "crates/js-tooling/Cargo.toml",
    "core": "crates/core-ir/Cargo.toml",
    "js": "crates/backend-js/Cargo.toml",
    "emitter": "emitter/Cargo.toml",
}
# Focused roots and prerequisites in serial build order.
MODELS = tuple("""CoreScalar CoreUnsignedValues LlbcUnsigned CoreByteSlices CoreByteBoundsReuse
    CoreInitialization CoreRecords CoreRecordStorage CoreStorageEffects CoreArrays CoreRecordPaths
    CoreCalls CoreControl ScalarCallLinking CoreAddJs CoreScalarJs ScalarBitOps ScalarWrapping
    ScalarCompare ScalarRanges ScalarIterators ScalarUnwrap""".split())
MODEL_IMPORTS = {model: lean_models.IMPORTS.get(model, ()) for model in MODELS}
SUITES = ("rust", "lean-models", "syntax", "async", "certificates", "certificate-preflight", "build", "scanner", "branching", "signed_float",
          "payload_enum", "result_try", "generics", "differential", "bit_ops", "wrapping_checked", "compare_not",
          "const_items", "ranges", "iterators", "closures", "collections", "unwrap", "records", "calls")


def fixture_selector(name):
    if name not in verify_certificates.SELECTORS:
        raise argparse.ArgumentTypeError(f"unknown fixture or export {name!r}. See --help for fixture names")
    return name


def parser():
    result = argparse.ArgumentParser(description=__doc__)
    result.add_argument("suite", choices=SUITES)
    result.add_argument("--crate", choices=CRATES, help="only with rust; default: all four crates")
    result.add_argument("--model", action="append", choices=MODELS, metavar="NAME",
                        help="lean-models only, repeat for a batch with imports (default all): " + ", ".join(MODELS))
    result.add_argument("--case", action="append", choices=verify_syntax.CASES, metavar="NAME",
                        help="syntax only, repeat to batch native/JS checks (default all): "
                        + ", ".join(verify_syntax.CASES))
    result.add_argument("--fixture", action="append", type=fixture_selector, metavar="NAME[.EXPORT]",
                        help="certificates or diagnostic certificate-preflight only, repeat groups or exports such as ConstItems.max_distance (default all): "
                        + ", ".join(verify_certificates.FIXTURES))
    result.add_argument("--jobs", type=int, choices=(1, 2),
                        help="concurrent lean-models, syntax or certificate checks (default 2, use 1 for serial)")
    result.add_argument("--aeneas-dir", type=Path, help="required except for rust/lean-models")
    result.add_argument("--timings-json", type=Path)
    return result


def check_models(run, targets, jobs):
    needed = set(targets or MODELS)
    for model in reversed(MODELS):
        if model in needed:
            needed.update(MODEL_IMPORTS[model])
    selected = {model: deps for model, deps in MODEL_IMPORTS.items() if model in needed}
    # Never reuse proof objects from another checkout or from previous runs.
    with tempfile.TemporaryDirectory() as folder:
        env = dict(os.environ, LEAN_PATH=folder)

        def check(model):
            run(["lean", "-DwarningAsError=true", "--root=proof", "-o",
                 Path(folder) / f"{model}.olean", ROOT / "proof" / f"{model}.lean"], env=env)

        lean_models.schedule(selected, jobs, check)


def execute(args):
    run = partial(TIMINGS.run, cwd=ROOT, check=True)
    if args.suite == "rust":
        for crate in ([args.crate] if args.crate else CRATES):
            run(["cargo", "test", "--locked", "--manifest-path", CRATES[crate],
                 "--target-dir", ROOT / "target/lint"])
        return
    if args.suite == "lean-models":
        check_models(run, args.model, args.jobs or 2)
        return
    bundle = args.aeneas_dir.resolve()
    if args.suite == "syntax":
        verify_syntax.check(ROOT, bundle, args.case, args.jobs or 2)
        return
    if args.suite == "async":
        with tempfile.TemporaryDirectory(prefix="vetch-async-") as folder:
            verify_async.check(bundle, Path(folder))
        return
    if args.suite == "certificate-preflight":
        if "VETCH_AENEAS_FIXTURE_MANIFEST" in os.environ:
            raise SystemExit("preflight cannot produce a certification manifest")
        verify_certificates.check(ROOT, bundle, args.fixture, args.jobs or 2, preflight=True)
        return
    if args.suite == "certificates":
        verify_certificates.check(ROOT, bundle, args.fixture, args.jobs or 2)
        return
    # Integration suites always rebuild their prerequisites; there is no stale-output bypass.
    run(["bash", "tools/build.sh", bundle])
    if args.suite == "build":
        return
    toolchain = re.search(r'^channel = "([^"]+)"$', (ROOT / "rust-toolchain.toml").read_text(), re.M)[1]
    env = dict(os.environ, RUSTUP_TOOLCHAIN=toolchain)
    with tempfile.TemporaryDirectory() as folder:
        temp = Path(folder)
        verify.stage_scalar_runtimes(temp)
        if args.suite == "calls":
            verify.verify_calls(ROOT, bundle, env, temp)
        else:
            getattr(verify, f"verify_{args.suite}")(bundle, env, temp)


def main(argv=None):
    cli = parser()
    args = cli.parse_args(argv)
    if args.crate and args.suite != "rust":
        cli.error("--crate is only valid with rust")
    if args.model and args.suite != "lean-models":
        cli.error("--model is only valid with lean-models")
    if args.case and args.suite != "syntax":
        cli.error("--case is only valid with syntax")
    if args.fixture and args.suite not in ("certificates", "certificate-preflight"):
        cli.error("--fixture is only valid with certificates or certificate-preflight")
    if args.jobs and args.suite not in ("lean-models", "syntax", "certificates", "certificate-preflight"):
        cli.error("--jobs requires lean-models, syntax, certificates or certificate-preflight")
    if args.suite not in ("rust", "lean-models") and args.aeneas_dir is None:
        cli.error("this suite requires --aeneas-dir (fresh build prerequisites)")
    try:
        selection = "".join(" " + name for name in (args.model or args.case or args.fixture or []))
        with TIMINGS.stage(f"focused {args.suite}{selection} (not the full merge gate)"):
            execute(args)
    finally:
        TIMINGS.write(args.timings_json)


if __name__ == "__main__":
    main()
