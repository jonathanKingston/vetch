"""Replay percent-encoding's private hex probe. This does not certify a JS decoder."""

import argparse
import json
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from certify_aeneas_units import kernel
from certify_vsimd import AXIOMS, check_reports
from toolchain_preflight import extraction_env
from upstream_toolchain_watch import ROOT, local_pins
from verify_char_predicates import _module

FIXTURE = ROOT / "tools/percent-helper"
PROBE = ["percent_encoding::after_percent_sign"]
DECODER = ["percent_encoding::percent_decode_str",
           "{impl core::iter::traits::iterator::Iterator for percent_encoding::PercentDecode}::next"]
FLAGS = ["--crate-name=percent_encoding", "--crate-type=rlib", "--edition=2018",
         "--cfg", 'feature="alloc"', "--cfg", 'feature="std"', "-C", "overflow-checks=on"]


def native(out, run):
    cache = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")) / "registry/cache"
    packages = tomllib.loads((ROOT / "emitter/Cargo.lock").read_text())["package"]
    package, = (p for p in packages if p["name"] == "percent-encoding")
    for name in ("lib.rs", "ascii_set.rs"):
        (out / name).write_bytes(_module(cache, package, name))
    run(["rustc", *FLAGS, "-C", "codegen-units=1", "lib.rs"])
    run(["rustc", "--edition=2024", "--extern", "percent_encoding=libpercent_encoding.rlib",
         "-C", "overflow-checks=on", "-C", "codegen-units=1", "-C", "strip=symbols",
         FIXTURE / "native.rs", "-o", "native"])
    print(run([out / "native"]).stdout.strip(), flush=True)


def calls(value):
    if isinstance(value, list):
        for item in value:
            yield from calls(item)
    elif isinstance(value, dict):
        if "Call" in value:
            yield value["Call"]["call"]["func"]["Regular"]["kind"]["Fun"]
        for item in value.values():
            yield from calls(item)


def locals_in(doc, version, roots, wasm):
    tr = doc["translated"]
    target, = tr["target_information"]
    if (doc["has_errors"] or doc["charon_version"] != version or tr["preset"] != "Aeneas"
            or tr["crate_name"] != "percent_encoding" or not tr["runtime_checks"]["overflow_checks"]
            or (target["value"]["target_pointer_size"] != (4 if wasm else 8))):
        raise AssertionError("incorrect percent-encoding extraction")
    local = {}
    for slot, decl in enumerate(tr["fun_decls"]):
        if not decl or not decl["item_meta"]["is_local"]:
            continue
        meta = decl["item_meta"]
        name = meta["name"][-1]["Ident"][0]
        if (slot != decl["def_id"] or name in local or meta["has_errors"] or decl["signature"]["is_unsafe"]
                or not decl["body"]["Structured"]):
            raise AssertionError(f"unexpected local declaration {name}")
        local[name] = decl
    started = {name for name, decl in local.items() if decl["item_meta"]["started_from"]}
    if started != {root.split("::")[-1] for root in roots}:
        raise AssertionError(f"unexpected roots {started}")
    return local


def extract(bundle, out, version, run):
    selections = {}
    for label, roots in (("AfterPercent", PROBE), ("Decoder", DECODER)):
        for wasm in (False, True):
            path = out / (label + ("Wasm" if wasm else "") + ".llbc")
            target = ["--target=wasm32-unknown-unknown"] if wasm else []
            run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
                 "--no-dedup-serialized-ast", *(f"--start-from={root}" for root in roots),
                 f"--dest-file={path}", "--", *FLAGS, *target, "lib.rs"])
            local = locals_in(json.loads(path.read_bytes()), version, roots, wasm)
            if local != selections.setdefault(label, local):
                raise AssertionError(f"host and wasm32 {label} local declarations differ")

    probe = selections["AfterPercent"]["after_percent_sign"]["item_meta"]
    caller = selections["Decoder"]
    callee = caller["after_percent_sign"]
    closure = caller["call_once"]
    source = probe["source_text"]
    if (set(selections["AfterPercent"]) != {"after_percent_sign"} or probe["attr_info"]["public"]
            or not source or source not in (out / "lib.rs").read_text()
            or source != callee["item_meta"]["source_text"]
            or closure["item_meta"]["name"][:-2] != caller["next"]["item_meta"]["name"]
            or list(calls(closure["body"])).count(callee["def_id"]) != 1):
        raise AssertionError("expected the same private helper in PercentDecode::next")
    print("LLBC host and wasm32 agree on the private helper and its real caller", flush=True)


def prove(bundle, out, env, run):
    model = out / "AfterPercent"
    model.mkdir()
    run([bundle / "aeneas", "-backend", "lean", "-split-files", "-dest", model,
         "-namespace", "AfterPercentModel", out / "AfterPercent.llbc"])
    template = (model / "FunsExternal_Template.lean").read_text()
    external = (FIXTURE / "FunsExternal.lean").read_text()
    binding = r'@\[rust_fun\s+"([^"]+)"\]\s+'
    names = re.findall(binding + r"axiom\s+([\w.]+)", template)
    if (len(names) != 5 or len(re.findall(r"(?m)^axiom\b", template)) != len(names)
            or names != re.findall(binding + r"def\s+([\w.]+)", external)):
        raise AssertionError("review Aeneas external models for after_percent_sign")
    copyfile(FIXTURE / "FunsExternal.lean", model / "FunsExternal.lean")
    copyfile(FIXTURE / "Cursor.lean", out / "Cursor.lean")
    lake = bundle / "backends/lean/.lake"
    libs = [out, lake / "build/lib/lean", *sorted(lake.glob("packages/*/.lake/build/lib/lean"))]
    lean = dict(env, LEAN_PATH=os.pathsep.join(map(str, libs)), LEAN_NUM_THREADS="1")
    for name in ("Types", "FunsExternal", "Funs"):
        path = model / f"{name}.lean"
        check_reports(kernel(lean, out, path, module=path.with_suffix(".olean")), [], name)
    reports = [f"'PercentCursor.digit_domain' {AXIOMS}",
               "'PercentCursor.decoded' depends on axioms: [propext, Quot.sound]",
               f"'PercentCursor.cursor' {AXIOMS}"]
    check_reports(kernel(lean, out, out / "Cursor.lean"), reports, "private hex probe")
    print("Lean proved the private Aeneas helper's byte and cursor under explicit core models")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="pinned Aeneas bundle")
    parser.add_argument("--quick", action="store_true", help="run native and LLBC checks only")
    args = parser.parse_args()
    bundle = args.bundle.resolve()
    pins = local_pins()
    env = extraction_env(bundle, aeneas=not args.quick)
    env.update(ELAN_TOOLCHAIN=pins["lean"], RUSTUP_AUTO_INSTALL="0")
    with TemporaryDirectory(prefix="percent-helper-") as tmp:
        out = Path(tmp).resolve()

        def run(command):
            result = subprocess.run(command, cwd=out, env=env, capture_output=True, text=True)
            if result.returncode:
                raise AssertionError(f"{command[0]} failed\n{result.stdout}\n{result.stderr}")
            return result

        native(out, run)
        extract(bundle, out, pins["charon_version"], run)
        if not args.quick:
            prove(bundle, out, env, run)


if __name__ == "__main__":
    main()
