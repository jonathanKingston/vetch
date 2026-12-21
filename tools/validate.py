"""Focused development checks. The merge gate remains tools/verify.py plus CI checks."""
import argparse
from functools import partial
import os
from pathlib import Path
import re
import tempfile

from validation_timing import TIMINGS
import verify

ROOT = Path(__file__).resolve().parents[1]
CRATES = {
    "ast": "crates/js-tooling/Cargo.toml",
    "core": "crates/core-ir/Cargo.toml",
    "js": "crates/backend-js/Cargo.toml",
    "emitter": "emitter/Cargo.toml",
}
# Topological order; all are standalone Std-only models or import predecessors.
MODELS = ("CoreScalar", "CoreUnsignedValues", "LlbcUnsigned", "CoreByteSlices", "CoreByteBoundsReuse", "CoreInitialization", "CoreRecords", "CoreRecordStorage", "CoreStorageEffects", "CoreArrays", "CoreRecordPaths",
          "CoreCalls", "CoreControl", "ScalarCallLinking", "CoreAddJs", "CoreScalarJs",
          "ScalarBitOps", "ScalarWrapping", "ScalarCompare", "ScalarRanges", "ScalarIterators", "ScalarUnwrap")
SUITES = ("rust", "lean-models", "build", "scanner", "branching", "signed_float", "payload_enum", "result_try", "generics", "bit_ops", "wrapping_checked", "compare_not", "const_items", "ranges", "iterators", "closures", "collections", "std_methods", "text_iterators", "vec_loops", "unwrap", "records", "calls")


def parser():
    result = argparse.ArgumentParser(description=__doc__)
    result.add_argument("suite", choices=SUITES)
    result.add_argument("--crate", choices=CRATES, help="only with rust; default: all four crates")
    result.add_argument("--aeneas-dir", type=Path, help="required except for rust/lean-models")
    result.add_argument("--timings-json", type=Path)
    return result


def execute(args):
    run = partial(TIMINGS.run, cwd=ROOT, check=True)
    if args.suite == "rust":
        for crate in ([args.crate] if args.crate else CRATES):
            run(["cargo", "test", "--locked", "--manifest-path", CRATES[crate],
                 "--target-dir", ROOT / "target/lint"])
        return
    if args.suite == "lean-models":
        # Never reuse proof objects from another checkout or from previous runs.
        with tempfile.TemporaryDirectory() as folder:
            env = dict(os.environ, LEAN_PATH=folder)
            for model in MODELS:
                run(["lean", "-DwarningAsError=true", "--root=proof", "-o",
                     Path(folder) / f"{model}.olean", ROOT / "proof" / f"{model}.lean"], env=env)
        return
    bundle = args.aeneas_dir.resolve()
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
    if args.suite not in ("rust", "lean-models") and args.aeneas_dir is None:
        cli.error("this suite requires --aeneas-dir (fresh build prerequisites)")
    try:
        with TIMINGS.stage(f"focused {args.suite} (not the full merge gate)"):
            execute(args)
    finally:
        TIMINGS.write(args.timings_json)


if __name__ == "__main__":
    main()
