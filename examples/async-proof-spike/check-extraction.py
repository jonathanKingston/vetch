#!/usr/bin/env python3
"""Measure async extraction independently of Vetch's source lowering.

By default each bundle runs 80 Charon probes over one ordinary control and
seven async Rust programs, five MIR choices, and structured LLBC plus ULLBC.
Each optional upstream bundle adds another 80 probes. Each fixture also goes
directly to the matching Aeneas Lean backend using its optimized LLBC.

The expected failures are part of this check. Charon can publish partial
output with exit status zero. Aeneas can write Lean despite reporting errors.
Neither counts as success. Exit status 1 means a tool failed unexpectedly or
the observed support boundary changed. No Lean kernel runs, toolchain installs
or permanent build products are needed. All bundles must use the installed
nightly-2026-11-25 Rust toolchain. Use --context-only to isolate a separate
Aeneas failure on a mutable task context with no coroutine present.

Run from the repository root with AENEAS_DIR set to the pinned bundle.
  python3 examples/async-proof-spike/check-extraction.py
  python3 examples/async-proof-spike/check-extraction.py --upstream /path/to/2026-12-14 --json
"""

import argparse
from collections import Counter
from itertools import product
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools"))
from validate_async_llbc import INDEXED, REVISIONS, declarations, read

RUST = "nightly-2026-11-25"
ENV = dict(os.environ, RUSTUP_TOOLCHAIN=RUST, RUSTUP_AUTO_INSTALL="0")
BUNDLES = {
    "historical": ("0.1.336", "e24d723784bbaf54f33165d3b50ef1fe056de168", "nightly-2026.12.06-7d2dc39"),
    "upstream": ("0.1.341", REVISIONS["0.1.341"], "nightly-2026.12.14-b89ab1e"),
    "pinned": (INDEXED, REVISIONS[INDEXED], "nightly-2026.12.21-6aaefc2"),
}
FIXTURES = ("ordinary", "noawait", "ready", "pending", "wake_once", "suspended", "controlled", "sequence")
STAGES = ("default", "built", "promoted", "elaborated", "optimized")
FORMATS = {"llbc": "Structured", "ullbc": "Unstructured"}
RUST_FLAGS = ["--edition=2024", "--crate-type=lib", "-C", "overflow-checks=on"]


def run(work, command, *, allow_failure=False):
    result = subprocess.run(command, cwd=work, env=ENV, timeout=90, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode and not allow_failure:
        raise ValueError(f"{' '.join(map(str, command))} exited {result.returncode}\n{result.stdout[-1200:]}")
    return result


def check_bundle(work, role, bundle):
    version, commit, release = BUNDLES[role]
    for tool, arg, expected in (("charon", "version", f"{version} ({commit})"),
                                ("charon", "toolchain-version", RUST),
                                ("aeneas", "-version", f"aeneas {release}")):
        actual = run(work, [bundle / tool, arg]).stdout.strip()
        if actual != expected:
            raise ValueError(f"{role} {tool} {arg} expected {expected}, got {actual}")


def typecheck(work):
    host = work / "libvetch_async_host.rlib"
    run(work, ["rustc", "--crate-name=vetch_async_host", "--edition=2024", "--crate-type=rlib",
               "-C", "overflow-checks=on", "-Funsafe-code", HERE / "async_host.rs", "-o", host])
    inputs = {}
    for name in FIXTURES:
        extern = ["--extern", f"vetch_async_host={host}"] if name in ("controlled", "sequence") else []
        inputs[name] = [*RUST_FLAGS, *extern, HERE / f"{name}.rs"]
        run(work, ["rustc", "-Funsafe-code", "--emit=metadata", *inputs[name]])
    return inputs


def translate(work, bundle, llbc, name, partial):
    dest = llbc.parent / f"{name}-lean"
    dest.mkdir()
    result = run(work, [bundle / "aeneas", "-backend", "lean", "-no-progress-bar",
                        "-dest", dest, llbc], allow_failure=True)
    log = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout)
    errors = [line.removeprefix("[Error] ").strip() for line in log.splitlines()
              if line.startswith("[Error]")]
    files = list(dest.glob("*.lean"))
    if name == "ordinary":
        if result.returncode or errors or not any("def add " in f.read_text() for f in files):
            raise ValueError(f"Aeneas failed the ordinary control\n{log[-1000:]}")
    else:
        blocker = ("Found type error in the output of charon" if partial else
                   "Invalid input for unop: transmute<core::ptr::non_null::NonNull<core::task::wake::Context")
        if result.returncode <= 0 or not any(blocker in e for e in errors):
            raise ValueError(f"{llbc.name} expected Aeneas rejection for {blocker}\n{log[-1000:]}")
    return {"exit": result.returncode, "errors": errors, "lean_files": len(files)}


def context_probe(work, role, bundle, mode):
    """No coroutine, Pin, Future, executor, unsafe code or source lowering."""
    folder = work / role / mode
    folder.mkdir(parents=True)
    ref = "&mut " if mode == "Mut" else "&"
    source = f"use std::task::Context;\npub fn nop(_cx: {ref}Context<'_>) {{}}\n"
    (folder / "probe.rs").write_text(source)
    flags = [*RUST_FLAGS, "-Funsafe-code", "probe.rs"]
    run(folder, ["rustc", "--emit=metadata", *flags])
    run(folder, [bundle / "charon", "rustc", "--preset=aeneas", "--mir=optimized", "--sysroot=default",
                 "--no-dedup-serialized-ast", "--dest-file=probe.llbc", "--", *flags])
    doc = read(folder / "probe.llbc")
    table = doc["translated"]
    if (doc["has_errors"] is not False or doc["charon_version"] != BUNDLES[role][0]
            or table["crate_name"] != "probe" or table["preset"] != "Aeneas"
            or table["files"][0]["contents"] != source):
        raise ValueError(f"{role} incomplete or unexpected Context extraction")
    fun, = [f for f in declarations(doc)["fun_decls"] if f and f["item_meta"]["is_local"]]
    arg, = fun["signature"]["inputs"]
    _, _, kind = arg["Untagged"]["Ref"]
    if (fun["item_meta"]["has_errors"] is not False or kind != mode
            or not fun["body"]["Structured"]["body"]["statements"]):
        raise ValueError(f"{role} missing {mode} Context body")
    result = run(folder, [bundle / "aeneas", "-backend", "lean", "probe.llbc", "-dest", ".",
                          "-abort-on-error", "-checks", "-no-progress-bar", "-sequential"], allow_failure=True)
    log = re.sub(r"\x1b\[[0-9;]*m", "", result.stdout)
    files = list(folder.glob("*.lean"))
    if mode == "Mut":
        expected = ("[Error] Unreachable\nSource: 'probe.rs', lines 2:0-2:36\n"
                    "Compiler source: symbolic/SymbolicToPureValues.ml, line 888")
        if result.returncode != 2 or log.count("[Error]") != 1 or expected not in log or files:
            raise ValueError(f"{role} unexpected mutable Context result\n{log[:1000]}")
    else:
        expected = "def nop (_cx : core.task.wake.Context) : Result Unit := do\n  ok ()\n"
        if (result.returncode or "[Error]" in log or files != [folder / "Probe.lean"]
                or expected not in files[0].read_text()):
            raise ValueError(f"{role} failed shared Context control\n{log[:1000]}")
    return {"reference": mode, "has_errors": False, "aeneas_exit": result.returncode,
            "matched": expected.strip()}


def probe(work, role, bundle, inputs, name, stage, fmt):
    llbc = work / role / stage / f"{name}.{fmt}"
    llbc.parent.mkdir(parents=True, exist_ok=True)
    flags = [] if stage == "default" else [f"--mir={stage}"]
    if fmt == "ullbc":
        flags.append("--ullbc")
    result = run(work, [bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default",
                        "--no-dedup-serialized-ast", *flags, f"--dest-file={llbc}", "--", *inputs[name]])
    doc = json.loads(llbc.read_bytes())
    table = doc["translated"]
    label = f"{role} {name} {stage} {fmt}"
    if (doc["charon_version"] != BUNDLES[role][0] or table["crate_name"] != name
            or table["preset"] != "Aeneas" or type(doc["has_errors"]) is not bool):
        raise ValueError(f"{label} unexpected extraction metadata")
    partial = doc["has_errors"]
    expect_partial = name != "ordinary" and (role == "historical" or stage in ("default", "built", "promoted"))
    if partial != expect_partial:
        raise ValueError(f"{label} unexpected has_errors={partial}\n{result.stdout[-1000:]}")
    reason = None
    if partial:
        reason = ("Coroutine types are not supported yet" if role == "historical"
                  else "Coroutines are only supported with `--mir elaborated|optimized`")
        if reason not in result.stdout:
            raise ValueError(f"{label} unexpected partial extraction\n{result.stdout[-1000:]}")
    else:
        local = [f for f in declarations(doc)["fun_decls"] if f and f["item_meta"]["is_local"]]
        if (len(local) < (1 if name == "ordinary" else 2)
                or any(f["item_meta"]["has_errors"] is not False or not isinstance(f["body"], dict)
                       or set(f["body"]) != {FORMATS[fmt]} for f in local)):
            raise ValueError(f"{label} missing translated local bodies")
    row = {"fixture": name, "mir": stage, "format": fmt, "exit": result.returncode,
           "has_errors": partial, "diagnostic": reason}
    if stage == "optimized" and fmt == "llbc":
        row["aeneas"] = translate(work, bundle, llbc, name, partial)
    return row


def summarize(role, rows):
    version, _, release = BUNDLES[role]
    print(f"\n{role} Charon {version} and Aeneas {release}")
    print(f"{'Clean extractions':<25}" + "".join(f"{x:>12}" for x in STAGES))
    for name, ordinary, fmt in (("Ordinary LLBC + ULLBC", True, None),
                                ("Async LLBC", False, "llbc"), ("Async ULLBC", False, "ullbc")):
        group = [r for r in rows if (r["fixture"] == "ordinary") == ordinary
                 and (not fmt or r["format"] == fmt)]
        cells = []
        for stage in STAGES:
            cases = [r for r in group if r["mir"] == stage]
            cells.append(f"{sum(not r['has_errors'] for r in cases)}/{len(cases)}")
        print(f"{name:<25}" + "".join(f"{x:>12}" for x in cells))
    reasons = Counter(r["diagnostic"] for r in rows if r["has_errors"])
    for message, count in reasons.items():
        print(f"  {count}/{len(rows)} partial with exit 0  {message}")
    direct = {r["fixture"]: r["aeneas"] for r in rows if "aeneas" in r}
    print(f"  Direct Aeneas generated the ordinary control and rejected {len(direct) - 1} async inputs.")
    errors = dict.fromkeys(error for result in direct.values() for error in result["errors"])
    for error in errors:
        affected = [name for name, result in direct.items() if error in result["errors"]]
        detail = "" if len(affected) == len(FIXTURES) - 1 else f" ({', '.join(affected)})"
        print(f"    {len(affected)} × {error}{detail}")


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--aeneas-dir", type=Path, default=os.environ.get("AENEAS_DIR"),
                        help="pinned 2026-12-21 bundle, defaults to AENEAS_DIR")
    parser.add_argument("--upstream", action="append", type=Path, default=[],
                        help="also check a historical 2026-12-06 or 2026-12-14 bundle (repeatable)")
    parser.add_argument("--json", action="store_true", help="print per-probe results as JSON on stdout")
    parser.add_argument("--context-only", action="store_true",
                        help="only compare empty functions taking mutable and shared task contexts")
    args = parser.parse_args()
    if not args.aeneas_dir:
        parser.error("pass --aeneas-dir or set AENEAS_DIR")
    bundles = {"pinned": args.aeneas_dir.resolve()}
    report = {}
    try:
        with tempfile.TemporaryDirectory(prefix="vetch-async-matrix-") as temp:
            work = Path(temp)
            for folder in args.upstream:
                bundle = folder.resolve()
                version = run(work, [bundle / "charon", "version"]).stdout.strip()
                role = next((key for key, (v, _, _) in BUNDLES.items() if version.startswith(v + " ")), None)
                if role is None:
                    raise ValueError(f"unknown Charon bundle {version}")
                if role in bundles:
                    raise ValueError(f"duplicate {role} bundle")
                bundles[role] = bundle
            for role, bundle in bundles.items():
                check_bundle(work, role, bundle)
            inputs = None if args.context_only else typecheck(work)
            for role, bundle in bundles.items():
                if args.context_only:
                    rows = [context_probe(work, role, bundle, mode) for mode in ("Mut", "Shared")]
                else:
                    rows = [probe(work, role, bundle, inputs, name, stage, fmt)
                            for name, stage, fmt in product(FIXTURES, STAGES, FORMATS)]
                version, commit, release = BUNDLES[role]
                report[role] = {"charon": version, "revision": commit, "aeneas": release, "cases": rows}
    except (OSError, ValueError, KeyError, TypeError, subprocess.SubprocessError) as error:
        print(f"Extraction check failed: {error}", file=sys.stderr)
        return 1
    if args.json:
        print(json.dumps({"rust": RUST, "bundles": report}, indent=2))
    elif args.context_only:
        for role, result in report.items():
            print(f"{role} Charon {result['charon']} extracted both Context inputs. "
                  f"Aeneas {result['aeneas']} rejected &mut at SymbolicToPureValues.ml:888 "
                  "and translated the shared reference.")
    else:
        print(f"Rust {RUST} type-checked all {len(inputs)} fixtures")
        print(f"{sum(len(result['cases']) for result in report.values())} Charon probes checked")
        for role, result in report.items():
            summarize(role, result["cases"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
