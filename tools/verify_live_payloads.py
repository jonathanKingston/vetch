"""Exercise live and owned payloads on the exact production comparison inputs."""
import hashlib
import json
from functools import partial
from pathlib import Path
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def replay(inputs, stage, bundle, target, env):
    run = partial(subprocess.run, cwd=ROOT, env=env, check=True)
    args = ["--locked", "--manifest-path", "emitter/Cargo.toml", "--target-dir", target]
    run(["cargo", "build", *args, "--example", "payload_check", "--example", "live_payload_check"])
    # Only these tests consume payload_enum.llbc. The numeric product
    # test in the same module runs on both targets in cli_equivalence/verify.sh.
    cases = [f"compilation::payloads::live::tests::{case}" for case in (
        "discriminant_and_bound_local_have_distinct_read_sites",
        "nested_projection_returns_to_the_parent_after_a_match",
        "exact_roles_and_private_entry_witness_are_required",
    )]
    tests = subprocess.run(
        ["cargo", "test", *args, "--lib", "--", "--ignored", "--exact", "--test-threads=1", *cases],
        cwd=ROOT, env={**env, "LLBC_LIVE_PAYLOAD": str(inputs / "payload_enum.llbc")},
        text=True, stdout=subprocess.PIPE)
    print(tests.stdout, flush=True)
    tests.check_returncode()
    for case in cases:
        if tests.stdout.splitlines().count(f"test {case} ... ok") != 1:
            raise ValueError(f"missing or repeated live payload Core check {case}")

    comparison = stage / "comparison"
    output = stage / "payloads"
    tools = target / "debug"
    owned = tools / "examples/payload_check"
    live = tools / "examples/live_payload_check"
    tsc = ROOT / "node_modules/typescript/bin/tsc"
    subprocess.run(["node", "tools/verify_shared_payloads.mjs", owned, inputs, stage / "native",
                    comparison, output, tsc, tools / "scalar-unit-emit"], cwd=ROOT,
                   env={**env, "LIVE_PAYLOAD_CHECK": str(live)}, check=True)
    # Fresh LLBC includes machine-specific paths. Bind the generated JS and
    # declarations independently from those raw input digests.
    payload = json.loads((output / "live-receipt.json").read_text())["payload_enum"]
    observations = payload.pop("observations")
    if payload != json.loads((ROOT / "tools/observable_views/live_payload_bytes.json").read_text()):
        raise ValueError("changed live payload output or mutation bytes")
    if observations != {"pinned": 11, "histories": 106, "cuts": 2225, "invalid": 45}:
        raise ValueError(f"changed payload observation inventory {observations}")

    source = inputs / "forward.llbc"
    run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
         "--no-dedup-serialized-ast", f"--dest-file={source}", "--",
         "--crate-name=forward_payload", "--crate-type=lib", "--edition=2024", "-C",
         "overflow-checks=on", "--out-dir", inputs, ROOT / "tools/observable_views/forward_payload.rs"])
    forward = stage / "forward"
    run(["node", "tools/observable_views/forward_payload.mjs", source, tools / "llbc-emit-js-legacy-reference",
         comparison / "scalar.mjs", owned, live, tsc, forward])
    # Rebuilt with the production compiler at 3769bd9c on the same source.
    for file, digest in {
        "single.old.mjs": "ca09a10fe193cbbcb3ebad8d71d79af5c30d65b540efbbee21be3fc301aab808",
        "single.old.d.mts": "d15080d0561e28e637761c158a06a5f3fb7008109aaf0c304caa187d8da697d6",
        "both.old.mjs": "44b31736f763a025b49aa8a81be1170d1d8d2844bd62e0f6df297c3c638340eb",
        "both.old.d.mts": "58baa9fa446cdb862f3a9e2c76934dfd380dc1a8b8ed24b010445ead75b523dc",
    }.items():
        if hashlib.sha256((forward / file).read_bytes()).hexdigest() != digest:
            raise ValueError(f"changed forwarding reference {file}")
    shutil.copyfile(ROOT / "tools/observable_views/test.html", stage / "live-payload.html")


def browser(chrome, flags, origin, stage):
    page = (stage / "live-payload.html").relative_to(ROOT).as_posix()
    subprocess.run(["node", ROOT / "tools/browser_completion.mjs", chrome, f"{origin}/{page}",
                    "LIVE PAYLOAD PASS", "Checking live payloads", stage / "live-browser", *flags],
                   stdout=subprocess.PIPE, check=True, timeout=45)
    print("Chromium passed live payload argument identity, exceptions and callee revalidation.")
