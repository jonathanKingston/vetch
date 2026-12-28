"""Fast native/JavaScript comparisons. No Aeneas extraction or proof verdicts."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import shlex
import subprocess
import tempfile
import traceback

from toolchain_preflight import extraction_env
from validation_timing import TIMINGS
import verify


# Only checks that can run from freshly built shared binaries. Keep
# scanner, browser, certificate and other dist-dependent checks in the full gate.
CASES = (
    "generated_scalars", "checked_add", "branching", "signed_float", "bit_ops",
    "wrapping_checked", "compare_not", "assertions", "u8_ops", "u64_ops", "byte_empty", "byte_index", "const_items", "decimal_step", "vec_sort",
    "ranges", "iterators", "closures", "shared_closures", "format_macro", "collections", "shared_vectors", "text_maps",
    "integer_to_string", "unwrap", "option_predicates", "ord_methods", "payload_enum",
    "record_proto", "result_try", "str_parse",
    "generics", "numeric_enum", "try_from_enum", "typed_host", "host_callbacks",
    "unsupported", "compositions", "examples", "crates",
)
UNIT_EMIT = {"branching", "signed_float", "bit_ops", "wrapping_checked", "generics"}
UNIT_CHECK = UNIT_EMIT | {"collections", "integer_to_string", "str_parse", "u64_ops"}


def prepare(root, bundle, cases):
    env = extraction_env(bundle)
    bins = ["llbc-emit-js"]
    if UNIT_EMIT.intersection(cases):
        bins.append("scalar-unit-emit")
    if UNIT_CHECK.intersection(cases):
        bins.append("scalar-unit-check")
    if "generated_scalars" in cases:
        bins.append("scalar-core-check")
    TIMINGS.run(["cargo", "build", "--locked", "--manifest-path", "emitter/Cargo.toml",
                 "--target-dir", root / "target/emitter", *[f"--bin={name}" for name in bins]],
                cwd=root, env=env, check=True)
    return env


def run_case(name, root, bundle, env, temp):
    if name in {"generated_scalars", "examples", "crates", "compositions", "shared_vectors", "shared_closures"}:
        getattr(verify, f"verify_{name}")(root, bundle, env, temp)
    elif name == "checked_add":
        module = verify.emit_fixture("checked_add", bundle, env, temp)
        subprocess.run(["node", "tools/checked_add.mjs", module], cwd=root, check=True, timeout=60)
    elif name in {"typed_host", "host_callbacks"}:
        llbc = verify.extract_fixture(name, bundle, env, temp)
        getattr(verify, f"verify_{name}")(root / "target/emitter/debug/llbc-emit-js", llbc, temp)
    else:
        getattr(verify, f"verify_{name}")(bundle, env, temp)


def check(root, bundle, selected, jobs):
    cases = list(dict.fromkeys(selected or CASES))
    with tempfile.TemporaryDirectory() as folder:
        batch = Path(folder)
        env = prepare(root, bundle, cases)

        def run(name):
            try:
                with TIMINGS.stage(f"syntax {name}"):
                    # Independent paths also isolate generated LLBC and refusal checks.
                    temp = batch / name
                    temp.mkdir()
                    run_case(name, root, bundle, env, temp)
            except (Exception, SystemExit):
                # Some verify.py checks report mismatches via SystemExit. Finish
                # the other groups, then fail the batch with a targeted rerun.
                traceback.print_exc()
                return name

        with ThreadPoolExecutor(max_workers=jobs) as pool:
            failed = [name for name in pool.map(run, cases) if name]
        print(f"Shared syntax comparisons passed {len(cases) - len(failed)}/{len(cases)} groups. "
              "No Lean certificates checked.", flush=True)
        if failed:
            rerun = ["python3", "tools/validate.py", "syntax", "--aeneas-dir", str(bundle)]
            if jobs == 1:
                rerun.extend(["--jobs", "1"])
            for name in failed:
                rerun.extend(["--case", name])
            raise SystemExit("Failed groups: " + ", ".join(failed) + "\nRerun: " + shlex.join(rerun))
