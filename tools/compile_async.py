#!/usr/bin/env python3
"""Compile a closed async Rust file to a shared JavaScript task kernel.

The caller explicitly drives the kernel via examples/async-proof-spike/driver.mjs.
Outputs must be fresh paths. --certify requires a Lean certificate for every
export of the emitted module and an event-trace proof relative to the
lowered Rust model.
"""
import argparse
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

from toolchain_preflight import extraction_env

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "target/compact-scanner"
BIN = TARGET / "debug"
RUST = ["--crate-name=vetch_async", "--edition=2024", "--crate-type=lib", "-C", "overflow-checks=on"]
OUTPUTS = [".lowered.rs", ".async.json", ".llbc", ".d.mts", ".upstream.llbc", ".certified", ".mjs"]


def build(env):
    subprocess.run(["cargo", "build", "--locked", "--quiet", "--manifest-path", ROOT / "emitter/Cargo.toml",
                    "--features", "backend-js/compact-control", "--target-dir", TARGET,
                    "--bin", "async-lower", "--bin", "llbc-emit-js"], cwd=ROOT, env=env, check=True)


def build_host(stage, env):
    """The only external Rust type accepted by this frontend comes from this checkout."""
    rlib = stage / "libvetch_async_host.rlib"
    subprocess.run(["rustc", "--crate-name=vetch_async_host", "--edition=2024", "--crate-type=rlib",
                    "-C", "overflow-checks=on", "-Funsafe-code",
                    ROOT / "examples/async-proof-spike/async_host.rs", "-o", rlib],
                   cwd=stage, env=env, check=True)
    return ["--extern", f"vetch_async_host={rlib}"]


def extract(charon, source, llbc, env, *, original=False, extern=()):
    flags = ["--mir=optimized"] if original else []
    subprocess.run([charon, "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
                    *flags, f"--dest-file={llbc}", "--", *RUST, *extern, source.name],
                   cwd=source.parent, env=env, check=True)
    if json.loads(llbc.read_bytes()).get("has_errors") is not False:
        raise ValueError(f"refusing partial Charon extraction of {source.name}")


def check_paths(output):
    if output.suffix != ".mjs":
        raise ValueError("expected an output ending in .mjs")
    for suffix in OUTPUTS:
        path = output.with_suffix(suffix)
        if os.path.lexists(path):
            raise ValueError(f"async output already exists: {path}")


def publish(stage_module, output, certify, upstream):
    """Claim a fresh basename with the first file. Publish the JS module last."""
    check_paths(output)
    created = []

    def install(source, dest):
        info = source.lstat()
        if stat.S_ISDIR(info.st_mode):
            dest.mkdir(mode=stat.S_IMODE(info.st_mode))
            created.append((dest, dest.lstat()))
            for entry in source.iterdir():
                install(entry, dest / entry.name)
        elif stat.S_ISREG(info.st_mode):
            # Staging is on the destination filesystem. Linking a complete
            # file is atomic and refuses to replace even a dangling symlink.
            os.link(source, dest)
            created.append((dest, source.lstat()))
        else:
            raise ValueError(f"unexpected staged file type: {source}")

    try:
        # Every build claims .lowered.rs first, regardless of optional outputs.
        for suffix in OUTPUTS:
            if (suffix == ".certified" and not certify) or (suffix == ".upstream.llbc" and not upstream):
                continue
            install(stage_module.with_suffix(suffix), output.with_suffix(suffix))
    except BaseException as error:
        # Release the claim last. Preserve replaced paths, edits and any
        # unrelated contents added to a certificate directory.
        for path, before in reversed(created):
            try:
                now = path.lstat()
                if not os.path.samestat(before, now):
                    continue
                if stat.S_ISDIR(before.st_mode):
                    path.rmdir()
                elif (before.st_size == now.st_size and before.st_mtime_ns == now.st_mtime_ns
                      and before.st_ctime_ns == now.st_ctime_ns):
                    path.unlink()
            except FileNotFoundError:
                pass
            except OSError as cleanup_error:
                error.add_note(f"async output cleanup: {cleanup_error}")
        raise


def compile_task(bundle, source, output, env, *, certify=False, upstream=None):
    """Use one source snapshot for the recognizer, rustc and optional MIR cross-check."""
    output = output.absolute()
    check_paths(output)
    companion = None
    output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output.parent, prefix=".vetch-async-") as temp:
        stage = Path(temp)
        original = stage / "input.rs"
        module = stage / output.name
        model = module.with_suffix(".lowered.rs")
        plan = module.with_suffix(".async.json")
        llbc = module.with_suffix(".llbc")
        original.write_bytes(source.read_bytes())
        subprocess.run([BIN / "async-lower", original, model, plan], env=env, check=True)
        tasks = json.loads(plan.read_bytes())["tasks"]
        extern = build_host(stage, env) if any(task["kind"] in ("controlled", "sequence") for task in tasks) else []
        # Reject ill-typed programs even if their syntax matches the supported grammar.
        subprocess.run(["rustc", *RUST, *extern, "-Funsafe-code", "--emit=metadata", original.name],
                       cwd=stage, env=env, check=True)
        if upstream:
            charon = upstream / "charon"
            toolchain = subprocess.check_output([charon, "toolchain-version"], text=True, env=env).strip()
            if toolchain != env["RUSTUP_TOOLCHAIN"]:
                raise ValueError("upstream Charon requires a different Rust nightly")
            evidence = module.with_suffix(".upstream.llbc")
            extract(charon, original, evidence, env, original=True, extern=extern)
            subprocess.run([sys.executable, "-B", ROOT / "tools/validate_async_llbc.py",
                            evidence, plan, "--charon", charon, "--source", original], cwd=ROOT, env=env, check=True)

        # Only the pinned schema and the ordinary production compiler generate code.
        extract(bundle / "charon", model, llbc, env)
        if upstream:
            from check_async_drops import check_drops, companion_source
            from validate_async_llbc import read

            # Reach rustc's generated destructor in an isolated second crate.
            # Neither augmented Rust nor its LLBC goes to the production compiler.
            document, description = read(evidence), read(plan)
            probe = stage / "drop-check"
            probe.mkdir()
            witness = probe / "input.rs"
            witness.write_text(companion_source(document, description))
            extract(charon, witness, probe / "input.llbc", env, original=True, extern=extern)
            companion = read(probe / "input.llbc")
            polls, live, done = check_drops(document, read(llbc), description, companion)
            print(f"Async comparison covered polls ({polls}), cancellations ({live}) and completed frames ({done})")
        bindings = stage / "bindings.json"
        inventory = stage / "exports.json"
        bindings.write_text('{"imports":{},"exports":{}}\n')
        subprocess.run([BIN / "llbc-emit-js", llbc, module, bindings, "--export-inventory", inventory],
                       cwd=ROOT, env=env, check=True)
        if certify:
            subprocess.run(["lake", "env", sys.executable, "-B", ROOT / "tools/certify_crate.py",
                            "--require", ROOT, bundle, llbc, bindings, module, inventory],
                           cwd=bundle / "backends/lean", env=env, check=True)
            # Check the protocol before publishing any files. Use the same
            # source snapshot that rustc type-checked, even if the input changed.
            subprocess.run([sys.executable, "-B", ROOT / "tools/verify_async_proof.py",
                            bundle, module, "--source", original], cwd=ROOT, env=env, check=True)
        publish(module, output, certify, upstream)
        print(f"Wrote {output} with the shared emitter")
        if certify:
            print(f"Kernel certificates in {output.with_suffix('.certified') / 'report.json'}")
        return companion  # available to verification controls only, never published


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--certify", action="store_true", help="require Lean to verify all lowered exports and the task protocol")
    parser.add_argument("--check-upstream", type=Path, metavar="BUNDLE",
                        help="also validate the original async MIR with isolated Charon 0.1.341 or 0.1.343")
    parser.add_argument("bundle", type=Path, help="the pinned Aeneas bundle directory")
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    try:
        bundle = args.bundle.resolve()
        check_paths(args.output)
        env = extraction_env(bundle, aeneas=args.certify)
        build(env)
        compile_task(bundle, args.source, args.output, env, certify=args.certify,
                     upstream=args.check_upstream.resolve() if args.check_upstream else None)
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"async compilation failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
