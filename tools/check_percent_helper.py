"""Replay percent-encoding's private hex probe. This does not certify a JS decoder."""

from llbc import llbc_decls, llbc_path
import argparse
from functools import partial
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
from test_validation import require_rejection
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


def call_sites(value):
    if isinstance(value, list):
        for item in value:
            yield from call_sites(item)
    elif isinstance(value, dict):
        if "Call" in value:
            yield value["Call"]["call"]["func"]["Regular"]["kind"]
        for item in value.values():
            yield from call_sites(item)


def locals_in(doc, version, roots, wasm):
    tr = doc["translated"]
    target, = tr["target_information"]
    if (doc["has_errors"] or doc["charon_version"] != version or tr["preset"] != "Aeneas"
            or tr["crate_name"] != "percent_encoding" or not tr["runtime_checks"]["overflow_checks"]
            or (target["value"]["target_pointer_size"] != (4 if wasm else 8))):
        raise AssertionError("incorrect percent-encoding extraction")
    local = {}
    for slot, decl in enumerate(llbc_decls(tr["fun_decls"])):
        if not decl or not decl["item_meta"]["is_local"]:
            continue
        meta = decl["item_meta"]
        name = llbc_path(meta["name"])[-1]["Ident"][0]
        if (slot != decl["def_id"] or name in local or meta["has_errors"] or decl["signature"]["is_unsafe"]
                or not decl["body"]["Structured"]):
            raise AssertionError(f"unexpected local declaration {name}")
        local[name] = decl
    started = {name for name, decl in local.items() if decl["item_meta"]["started_from"]}
    if started != {root.split("::")[-1] for root in roots}:
        raise AssertionError(f"unexpected roots {started}")
    return local


def challenge(check, record, key, replacement, reason):
    """Change one LLBC field and require the specific validator to reject it."""
    original = record[key]
    try:
        record[key] = replacement
        check()
    except AssertionError as error:
        if not str(error).startswith(reason):
            raise
        return
    finally:
        record[key] = original
    raise AssertionError(f"accepted altered LLBC field {key}")


def check_link(selections, source_file):
    probe = selections["AfterPercent"]["after_percent_sign"]["item_meta"]
    caller = selections["Decoder"]
    callee = caller["after_percent_sign"]
    closure = caller["call_once"]
    source = probe["source_text"]
    sites = [site for site in call_sites(closure["body"]) if site["Fun"] == callee["def_id"]]
    if (set(selections["AfterPercent"]) != {"after_percent_sign"} or probe["attr_info"]["public"]
            or not source or source not in source_file or source != callee["item_meta"]["source_text"]
            or llbc_path(closure["item_meta"]["name"])[:-2] != llbc_path(caller["next"]["item_meta"]["name"])
            or len(sites) != 1):
        raise AssertionError("expected the same private helper in PercentDecode::next")
    return sites[0]


def extract(bundle, out, version, run):
    selections = {}
    for label, roots in (("AfterPercent", PROBE), ("Decoder", DECODER)):
        for wasm in (False, True):
            path = out / (label + ("Wasm" if wasm else "") + ".llbc")
            target = ["--target=wasm32-unknown-unknown"] if wasm else []
            run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
                 "--no-dedup-serialized-ast", *(f"--start-from={root}" for root in roots),
                 f"--dest-file={path}", "--", *FLAGS, *target, "lib.rs"])
            doc = json.loads(path.read_bytes())
            check = partial(locals_in, doc, version, roots, wasm)
            local = check()
            if local != selections.setdefault(label, local):
                raise AssertionError(f"host and wasm32 {label} local declarations differ")

            if roots == PROBE:
                tr = doc["translated"]
                helper = local["after_percent_sign"]
                reason = "incorrect percent-encoding extraction"
                challenge(check, tr["target_information"][0]["value"], "target_pointer_size",
                          8 if wasm else 4, reason)
                challenge(check, tr["runtime_checks"], "overflow_checks", False, reason)
                challenge(check, helper["signature"], "is_unsafe", True, "unexpected local declaration")
                challenge(check, helper["item_meta"], "started_from", False, "unexpected roots")

    link = partial(check_link, selections, (out / "lib.rs").read_text())
    site = link()
    caller = selections["Decoder"]
    reason = "expected the same private helper"
    challenge(link, site, "Fun", caller["percent_decode"]["def_id"], reason)
    challenge(link, caller["after_percent_sign"]["item_meta"], "source_text", "", reason)
    print("LLBC host and wasm32 agree on the private helper and its real caller. "
          "All ten altered inputs were rejected", flush=True)


def check_refusal(checked, path, line):
    diagnostic = require_rejection(checked, "percent cursor rollback", mode="kernel-false-claim")
    advanced = "ok (none, { slice := it.slice, i := it.i + 2 })"
    original = "ok (none, it)"
    message = (f"{path}:{line}:2: error: Tactic `rfl` failed: The left-hand side {advanced} "
               f"is not definitionally equal to the right-hand side {original} "
               f"case neg it : Iter ⊢ {advanced} = {original}")
    if " ".join(diagnostic.split()) != message:
        raise AssertionError(f"expected only the low-digit cursor discrepancy\n{diagnostic}")


def rollback_control(lean, out, model):
    """Replay the same claim after committing both reads on a malformed low digit."""
    generated = (model / "Funs.lean").read_text()
    # The first residual return is adjacent to the successful two-digit return.
    returns = re.findall(r"(?m)^ +ok \((some )?(\w+), (\w+)\)$", generated)
    if (len(returns) != 5 or not returns[0][0]
            or any(some or it != "iter" for some, _, it in returns[1:])):
        raise AssertionError("review generated percent helper return sites")
    old = f"ok ({returns[1][1]}, iter)"
    new = f"ok ({returns[1][1]}, {returns[0][2]})"
    if old == new or generated.count(old) != 1:
        raise AssertionError("expected one low-digit rollback site")

    # A separate file avoids accidentally importing the successful Funs.olean.
    # Preserve cursor's proof, then require its remaining goal to be precisely
    # the two-byte commit against the original cursor before attempting rfl.
    _, proof = (out / "Cursor.lean").read_text().split("public import AfterPercent.Funs\n")
    proof, _ = proof.split("#print axioms digit_domain")
    text = generated.replace(old, new) + "\n" + proof
    text += "  change Result.ok ((none : Option Std.U8), {it with i := it.i + 2}) = Result.ok (none, it)\n"
    text += "  clear b lo a hi\n"
    line = text.count("\n") + 1
    path = out / "BadRollback.lean"
    path.write_text(text + "  rfl\nend PercentCursor\n")
    check_refusal(kernel(lean, out, path), path, line)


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
    rollback_control(lean, out, model)
    print("Lean proved the private Aeneas helper and rejected an incorrect low-digit commit")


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
