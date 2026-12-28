"""Report Vetch emission, Node syntax and export arities for selected registry functions.

Run after building the locked emitter to populate Cargo's cache. Normal compiler
refusals are observations. Node links the JS without executing its body. For
native comparisons run validate.py syntax --case crates.
"""

import argparse
from functools import partial
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import tomllib

from crate_parity import (NOM_PREDICATES, VISIBILITY_REFUSAL, check_arity_report,
                          emit_registry_roots, extraction_arities)
from test_validation import require_rejection
from toolchain_preflight import ROOT, extraction_env

# Charon needs definition paths, even for functions re-exported at the root.
SAMPLES = {
    "nom": tuple(f"character::{name}" for name in NOM_PREDICATES),
    "oxc_data_structures": ("str::const_str_eq", "branch_hints::likely", "branch_hints::unlikely"),
    "bytecount": ("count", "naive::naive_count", "naive::naive_count_32", "naive::naive_num_chars"),
    "percent-encoding": ("percent_encode_byte", "percent_decode_str"),
    "phf_shared": ("displace", "ptrhash::fast_reduct32", "ptrhash::hash_pilot"),
    "minimal-lexical": ("mask::lower_n_mask", "mask::nth_bit"),
    "vsimd": ("hex::unhex",),
    "fastrand": ("global_rng::get_seed",),
    "unicode-ident": ("is_xid_start", "is_xid_continue"),
    "oxc_span": ("edit_distance::min_edit_distance",),
}
FEATURES = {"phf_shared": ["ptrhash"], "oxc_data_structures": ["branch_hints", "str"]}

# The shared compiler reports the failed check without prefixing a root.
# Review any new diagnostic before counting it as a syntax refusal. A parser,
# CLI or publication failure also exits 1 and must still break the survey.
REFUSALS = frozenset(f"LLBC emission failed: {reason}\n" for reason in (
    "missing public module or same-name re-export evidence",
    "const item requires a scalar type",
    "storage plan requires u32/bool/unit or flat records",
    "unsupported closure capture arity",
    "unsupported integer range iterator",
    "unsupported or unused byte slice source region",
    "wire Vec::index requires exact shared usize and Global allocator instantiation",
))

# Link without evaluating any emitted code. Function declarations are initialized
# during linking, so Node can inspect their actual names and arities. Shared
# modules for these unhosted functions must be self-contained.
CHECK_MODULE = """
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { SourceTextModule } from "node:vm";
const module = new SourceTextModule(readFileSync(process.argv[1], "utf8"));
await module.link(name => assert.fail("unexpected shared module import " + name));
const expected = JSON.parse(process.argv[2]);
assert.deepEqual(Object.keys(module.namespace), Object.keys(expected).sort());
for (const [name, arity] of Object.entries(expected)) {
    assert.equal(typeof module.namespace[name], "function", name);
    assert.equal(module.namespace[name].length, arity, name);
}
"""


def registry(lock):
    return {(p["name"], p["version"], p["source"], p["checksum"])
            for p in tomllib.loads(lock.read_text())["package"] if "source" in p}


def prepare_manifest(work, run):
    # Let Cargo prune a copy of the emitter lock to just this dependency graph.
    lock = work / "Cargo.lock"
    shutil.copyfile(ROOT / "emitter/Cargo.lock", lock)
    pins = registry(lock)
    versions = {}
    lines = ['[workspace]', '[package]', 'name = "vetch-probe"', 'version = "0.0.0"',
             'edition = "2024"', '[lib]', 'path = "lib.rs"', '[dependencies]']
    for package in SAMPLES:
        version, = (v for name, v, _, _ in pins if package == name)
        versions[package] = version
        features = json.dumps(FEATURES.get(package, []))
        lines.append(f'{package} = {{ version = "={version}", features = {features} }}')
    (work / "Cargo.toml").write_text("\n".join(lines) + "\n")
    (work / "lib.rs").touch()
    run(["cargo", "metadata", "--offline", "--format-version=1"], stdout=subprocess.DEVNULL)
    resolved = registry(lock)
    if resolved - pins or SAMPLES.keys() - {name for name, *_ in resolved}:
        raise ValueError("probe dependencies differ from emitter/Cargo.lock")
    return versions


def probe(run, charon, directory, package, paths):
    directory.mkdir()
    llbc, js = directory / "input.llbc", directory / "out.mjs"
    bindings, arities = directory / "bindings.json", directory / "exports.json"
    crate = package.replace("-", "_")
    roots = [f"{crate}::{p}" for p in paths]
    print(f"Extracting {', '.join(roots)}", file=sys.stderr)
    run([charon, "cargo", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
         *(f"--start-from={r}" for r in roots), f"--dest-file={llbc}",
         "--", "--lib", "-p", package, "--locked", "--offline", "--quiet"])
    expected = extraction_arities(llbc, package, roots)
    bindings.write_text(json.dumps({"imports": {}, "export_only": list(expected)}))
    result = run([ROOT / "target/emitter/debug/llbc-emit-js", llbc, js, bindings,
                  "--export-arities", arities], check=False, capture_output=True, text=True)
    files = (js, js.with_suffix(".d.mts"), arities)

    def refusal(failed):
        require_rejection(failed, package, diagnostic="LLBC emission failed:")
        if any(f.exists() for f in files) or failed.stdout or failed.stderr not in REFUSALS:
            raise ValueError(f"Unexpected emitter failure for {roots}: {failed}")
        return {"emission": "refused", "reason": failed.stderr.strip(), "node_check": None}

    if result.returncode:
        denied = refusal(result)
        if result.stderr != VISIBILITY_REFUSAL or not any("::" in path for path in paths):
            return denied
        # A successful Cargo job must independently reproduce the initial
        # extraction. No activation evidence is accepted for detached LLBC.
        detached = llbc.read_bytes()
        guarded = directory / "guarded.llbc"
        files = (*files, guarded)
        result = emit_registry_roots(run, ROOT / "target/emitter/debug/llbc-emit-js",
                                     charon, package, paths, guarded, js, bindings, arities)
        if result.returncode:
            return refusal(result)
        if result.stdout or result.stderr or not guarded.is_file() or guarded.read_bytes() != detached:
            raise ValueError(f"Unexpected guarded extraction for {roots}")
    if any(not f.is_file() or not f.read_bytes().strip() for f in files):
        raise ValueError(f"Incomplete outputs for {roots}")
    check_arity_report(arities, expected, roots)
    run(["node", "--experimental-vm-modules", "--disable-warning=ExperimentalWarning",
         "--input-type=module", "-e", CHECK_MODULE, js, json.dumps(expected)], timeout=30)
    return {"emission": "accepted", "node_check": "passed"}


def main(argv=None):
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--aeneas-dir", required=True, type=Path)
    cli.add_argument("--crate", action="append", choices=SAMPLES,
                     help="limit extraction to these crates (repeatable, default all)")
    args = cli.parse_args(argv)
    charon = args.aeneas_dir.resolve() / "charon"
    env = dict(extraction_env(charon.parent), CARGO_NET_OFFLINE="true",
               CARGO_PROFILE_DEV_OVERFLOW_CHECKS="true", CARGO_TARGET_DIR=str(ROOT / "target/crate-parity"))
    subprocess.run(["cargo", "build", "--locked", "--offline", "--manifest-path",
                    "emitter/Cargo.toml", "--target-dir", "target/emitter", "--bin", "llbc-emit-js"],
                   cwd=ROOT, env=env, check=True)
    rows = []
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        run = partial(subprocess.run, cwd=work, env=dict(env, CARGO_BUILD_JOBS="1"), check=True)
        versions = prepare_manifest(work, run)
        for package in dict.fromkeys(args.crate or SAMPLES):
            names = SAMPLES[package]
            # Split unsupported functions so one refusal doesn't mask all later ones.
            groups = [names] if package == "nom" else [(name,) for name in names]
            for paths in groups:
                result = probe(run, charon, work / str(len(rows)), package, paths)
                rows.append({"crate": package, "version": versions[package],
                             "roots": paths, "extracted": True, **result})
    print(json.dumps(rows, indent=2))


if __name__ == "__main__":
    main()
