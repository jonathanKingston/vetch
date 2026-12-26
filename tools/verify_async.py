#!/usr/bin/env python3
"""Compare Rust async tasks with shared JavaScript, optionally validating each export in Lean."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import compile_async
from toolchain_preflight import extraction_env
from validation_timing import TIMINGS
from verify_async_runtime import FIXTURES, verify as replay

ROOT = compile_async.ROOT
SPIKE = ROOT / "examples/async-proof-spike"


def stage_demo(modules, site):
    """Publish only the two tested kernels, their host and the local example."""
    demo = SPIKE / "demo"
    sources = (modules / "controlled.mjs", modules / "sequence.mjs",
               SPIKE / "driver.mjs", SPIKE / "browser.mjs",
               demo / "demo.mjs", demo / "message.txt", demo / "index.html")
    files = {path.name: path.read_bytes() for path in sources}
    site.mkdir(parents=True, exist_ok=False)
    for name, data in files.items():
        with (site / name).open("xb") as output:
            output.write(data)


def check_proofs(proofs, jobs, certify):
    """Run each fixture once. Keep the requested order for focused failure reruns."""
    names = list(dict.fromkeys(proofs))
    if jobs not in (1, 2):
        raise ValueError("expected one or two async proof workers")
    if jobs == 1 or len(names) < 2:
        return [name for name in names if not certify(name)]
    # Each task owns a different directory, model and certificate group. Start
    # the two longest histories first so their many edits can overlap.
    first = {"sequence": 0, "controlled": 1}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = {name: pool.submit(certify, name) for name in sorted(names, key=lambda n: first.get(n, 2))}
        return [name for name in names if not pending[name].result()]


def check(bundle, modules, *, upstream=None, both=False, proofs=(), mutations=False,
          chrome=None, no_sandbox=False, jobs=1):
    """Always rebuild. A directory of outputs is evidence, never a cache of successful checks."""
    env = extraction_env(bundle, aeneas=bool(proofs))
    env.update(LEAN_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH", None)
    with TIMINGS.stage("async shared compiler"):
        compile_async.build(env)
        alternate = None
        if both:
            target = ROOT / "target/emitter"
            TIMINGS.run(["cargo", "build", "--quiet", "--locked", "--manifest-path", ROOT / "emitter/Cargo.toml",
                         "--target-dir", target, "--bin", "llbc-emit-js"], cwd=ROOT, env=env, check=True)
            alternate = target / "debug/llbc-emit-js"

    for name in FIXTURES:
        source = SPIKE / f"{name}.rs"
        module = modules / f"{name}.mjs"
        with TIMINGS.stage(f"async compile {name}"):
            companion = compile_async.compile_task(bundle, source, module, env, upstream=upstream)
        if upstream:
            from check_async_evidence import verify_await_binding, verify_bridge_rejections, verify_rejections

            with TIMINGS.stage(f"async upstream controls {name}"):
                verify_rejections(module.with_suffix(".upstream.llbc"), module.with_suffix(".async.json"),
                                  upstream / "charon", source)
                verify_bridge_rejections(module, companion)
                if name in ("ready", "controlled"):
                    verify_await_binding(bundle, source, module, env, upstream)

    with TIMINGS.stage("async Rust and shared JavaScript"):
        replay(ROOT, bundle, env, modules, alternate=alternate)
        TIMINGS.run(["node", ROOT / "tools/verify_async_promises.mjs", modules / "controlled.mjs"],
                    cwd=ROOT, env=env, check=True)
    if chrome:
        flags = ["--chrome-no-sandbox"] if no_sandbox else []
        with TIMINGS.stage("async browser promises, timers and fetch"), tempfile.TemporaryDirectory() as tmp:
            site = Path(tmp) / "site"
            stage_demo(modules, site)
            TIMINGS.run(["node", ROOT / "tools/verify_async_browser.mjs", modules / "controlled.mjs",
                         modules / "sequence.mjs", "--demo", site, "--chrome", chrome, *flags],
                        cwd=ROOT, env=env, check=True)
    if not proofs:
        print("Async runtime checks passed. Lean was not requested.")
        return

    # Finish the cheap checks before paying for the kernel. Derive the
    # export inventory again and require the already tested bytes exactly.
    import certify_crate
    import verify_async_proof

    with tempfile.TemporaryDirectory(prefix="async-inventory-") as scratch, \
            verify_async_proof.proof_batch(bundle, env, sequence="sequence" in proofs) as checker:
        folder = Path(scratch)
        bindings = folder / "bindings.json"
        bindings.write_text('{"imports":{},"exports":{}}\n')

        def certify(name):
            module = modules / f"{name}.mjs"
            llbc = module.with_suffix(".llbc")
            inventory = folder / f"{name}.inventory.json"
            comparison = folder / f"{name}.mjs"
            try:
                with TIMINGS.stage(f"async kernel {name}"):
                    subprocess.run([compile_async.BIN / "llbc-emit-js", llbc, comparison, bindings,
                                    "--export-inventory", inventory], cwd=ROOT, env=env, check=True)
                    for suffix in [".mjs", ".d.mts"]:
                        if module.with_suffix(suffix).read_bytes() != comparison.with_suffix(suffix).read_bytes():
                            raise ValueError(f"async inventory replay differs for {name}{suffix}")
                    with TIMINGS.stage(f"async export certificates {name}"):
                        result = certify_crate.certify_output(
                            ROOT, bundle, llbc, bindings, module, inventory, require=True, checker=checker)
                        if result != 0:
                            raise ValueError("incomplete export certificates")
                    with TIMINGS.stage(f"async protocol {name}"):
                        verify_async_proof.verify_proof(bundle, module, SPIKE / f"{name}.rs",
                                                        checker, mutations=mutations)
                return True
            except (OSError, KeyError, TypeError, AssertionError, SystemExit, subprocess.CalledProcessError, ValueError) as error:
                print(f"Async verification failed for {name}: {error}", file=sys.stderr)
                return False

        failures = check_proofs(proofs, jobs, certify)
    if failures:
        cases = " ".join(f"--proof-case {name}" for name in failures)
        raise SystemExit(f"Failed async certificates. Rerun with {cases}" + (" --mutations" if mutations else ""))
    print(f"Async kernel checks passed for {len(set(proofs))} fixtures.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="pinned Aeneas bundle")
    parser.add_argument("--demo", type=Path, metavar="SITE", help="publish a browser demo in a fresh directory")
    parser.add_argument("--output", type=Path, help="fresh directory to keep artifacts")
    parser.add_argument("--both-profiles", action="store_true", help="also replay with the ordinary shared profile")
    parser.add_argument("--check-upstream", type=Path, metavar="BUNDLE", help="check original coroutine LLBC with the pinned bundle or Charon 0.1.341")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--proofs", action="store_true", help="require all export certificates and protocol theorems")
    group.add_argument("--proof-case", action="append", choices=FIXTURES, help="check one protocol, repeatable")
    parser.add_argument("--mutations", action="store_true", help="kernel rejection tests for the requested proofs")
    parser.add_argument("--jobs", type=int, choices=(1, 2),
                        help="concurrent proof fixtures (default VETCH_AENEAS_FIXTURE_WORKERS or 1)")
    parser.add_argument("--chrome", type=Path, help="add live browser integration checks")
    parser.add_argument("--chrome-no-sandbox", action="store_true")
    parser.add_argument("--timings-json", type=Path)
    args = parser.parse_args()
    proofs = FIXTURES if args.proofs else args.proof_case
    if args.mutations and not proofs:
        parser.error("--mutations requires --proofs or --proof-case")
    if args.jobs and not proofs:
        parser.error("--jobs requires --proofs or --proof-case")
    workers = os.environ.get("VETCH_AENEAS_FIXTURE_WORKERS", "1") if proofs and not args.jobs else "1"
    if workers not in ("1", "2"):
        parser.error("VETCH_AENEAS_FIXTURE_WORKERS must be 1 or 2")
    if args.chrome_no_sandbox and not args.chrome:
        parser.error("--chrome-no-sandbox needs --chrome")
    if args.demo:
        if os.path.lexists(args.demo):
            parser.error("--demo requires a fresh directory")
        for path in (args.output, args.timings_json):
            if path and path.resolve().is_relative_to(args.demo.resolve()):
                parser.error("keep verification outputs outside the demo directory")
    if args.output:
        args.output.mkdir(parents=True, exist_ok=False)
    directory = (nullcontext(args.output) if args.output else tempfile.TemporaryDirectory(prefix="vetch-async-"))
    try:
        with directory as out, TIMINGS.stage("async verification"):
            check(args.bundle.resolve(), Path(out).absolute(), both=args.both_profiles,
                  upstream=args.check_upstream.resolve() if args.check_upstream else None,
                  proofs=proofs, mutations=args.mutations, chrome=args.chrome, no_sandbox=args.chrome_no_sandbox,
                  jobs=args.jobs or int(workers))
            if args.demo:
                stage_demo(Path(out), args.demo)
                print(f"Async browser demo in {args.demo}")
    finally:
        TIMINGS.write(args.timings_json)


if __name__ == "__main__":
    main()
