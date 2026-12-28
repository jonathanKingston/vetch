"""Compare complete Cargo crates compiled by the shared emitter against Rust."""

import subprocess

from validation_timing import TIMINGS
from verify_byte_vectors import verify as verify_byte_vectors
from verify_local_loans import verify as verify_local_loans


def verify(root, bundle, rust_env, temp):
    env = dict(rust_env, CARGO_PROFILE_DEV_OVERFLOW_CHECKS="true", CARGO_NET_OFFLINE="true")
    modules = []
    for crate, run_check in [
        (root / "examples/quickstart", True),
        (root / "examples/byte-vectors", True),
        (root / "tools/fixtures/certify-crate", False),
    ]:
        llbc = temp / f"example-{crate.name}.llbc"
        output = llbc.with_suffix(".mjs")
        TIMINGS.run([bundle / "charon", "cargo", "--preset=aeneas", "--sysroot=default",
                     "--no-dedup-serialized-ast", f"--dest-file={llbc}", "--", "--locked", "--offline"],
                    cwd=crate, check=True, env=dict(env, CARGO_TARGET_DIR=str(temp / "example-target")))
        TIMINGS.run([root / "target/emitter/debug/llbc-emit-js", llbc, output, crate / "bindings.json"],
                    cwd=root, check=True)
        if run_check:
            TIMINGS.run(["node", crate / "check.mjs", output], cwd=root, check=True, timeout=60)
        if crate.name == "quickstart":
            verify_local_loans(root, llbc, crate / "bindings.json", quickstart=True)
        if crate.name == "byte-vectors":
            verify_byte_vectors(root, llbc)
        modules.append(output)

    native = TIMINGS.run(["cargo", "run", "--quiet", "--locked", "--offline", "--bin", "vetch-examples"],
                         cwd=root / "tools/crate-parity", check=True, stdout=subprocess.PIPE,
                         env=dict(env, CARGO_TARGET_DIR=str(root / "target/crate-parity")))
    TIMINGS.run(["node", root / "tools/example_crates.mjs", *modules],
                cwd=root, check=True, input=native.stdout, timeout=60)
