"""Check the byte table initializer and the exact shared JavaScript for vsimd::hex::unhex."""

import json
import os
from pathlib import Path
import re
from shutil import copyfile

from test_validation import require_rejection

FIXTURE = ("VsimdHex", None, "vsimd", "HexModel.hex", ["unhex"])
AXIOMS = "depends on axioms: [propext, Classical.choice, Quot.sound]"
TABLE = [f"'HexModel.{name}' {AXIOMS}" for name in (
    "parse_hex_total", "unhex_table_correct", "unhex_eq_parse_hex", "unhex_total", "unhex_value")]
PARSE = ["'VsimdCheck.exact_file' does not depend on any axioms", f"'VsimdCheck.parses' {AXIOMS}"]
CORRESPONDENCE = [f"'VsimdCheck.unhex_correct' {AXIOMS}"]


def edits(text):
    """Every changed module must parse. Pin all differing inputs for preflight."""
    digits = [*range(48, 58), *range(65, 71), *range(97, 103)]
    for label, old, new, witnesses in (
        ("strict guard", "> 255)", "> 254)", [255]),
        ("wrong digit", "\t\t0,\n\t\t1,", "\t\t9,\n\t\t1,", [48]),
        ("constant index", "$s8_table[$s7_argument]", "$s8_table[0]", digits),
    ):
        if text.count(old) != 1:
            raise AssertionError(f"missing unique unhex edit site for {label}")
        yield label, text.replace(old, new), witnesses


def check_reports(result, expected, label):
    if result.returncode or result.stderr or result.stdout.splitlines() != expected:
        raise AssertionError(f"{label}: unexpected Lean output\n{result.stdout}{result.stderr}")


def refutation(checked, certificate, line, witness, label):
    """Only the closed check at the selected byte may fail, after a successful parse."""
    diagnostic = require_rejection(checked, label)
    error = re.search(r"^(.+?\.lean):(\d+):\d+: error:", diagnostic, re.M)
    prop = f"decide (VsimdCheck.checkByte {witness} = true) = true"
    expected = ("(kernel) application type mismatch id (Eq.refl true) "
                f"argument has type true = true but function has type {prop} → {prop}")
    if (not error or Path(error[1]).resolve() != certificate.resolve() or int(error[2]) != line
            or diagnostic[:error.start()].splitlines() != PARSE
            or " ".join(diagnostic[error.end():].split()) != expected):
        raise AssertionError(f"{label}: expected a failed lookup at {witness}\n{diagnostic}")


def prepare(bundle, out, run, kernel):
    # Only the LLBC filename changes. Preserve the target metadata in each input.
    wasm = out / "wasm"
    wasm.mkdir()
    (out / "vsimd-wasm.llbc").rename(wasm / "VsimdHex.llbc")
    for suffix in (".mjs", ".d.mts"):
        if (out / f"vsimd{suffix}").read_bytes() != (out / f"vsimd-wasm{suffix}").read_bytes():
            raise AssertionError(f"unhex: differing target artifacts for {suffix}")
    for folder in (out, wasm):
        run([bundle / "aeneas", "-backend", "lean", "-dest", folder, "-namespace", "HexModel",
             folder / "VsimdHex.llbc"])
    model = out / "VsimdHex.lean"
    if model.read_bytes() != (wasm / model.name).read_bytes():
        raise AssertionError("unhex: differing target models")
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ.get("LEAN_PATH", ""))
    check_reports(kernel(env, out, model, module=model.with_suffix(".olean")), [], "unhex model")
    return env


def check(root, bundle, out, run, kernel, *, preflight):
    """Use one proof only after both freshly translated models and both modules match."""
    out = out.resolve()
    env = prepare(bundle, out, run, kernel)
    source = root / "tools/vsimd"
    js = out / "vsimd.mjs"
    changes = []
    for idx, (label, changed, witnesses) in enumerate(edits(js.read_text())):
        dest = out / f"edit{idx}" / js.name
        dest.parent.mkdir()
        dest.write_text(changed)
        changes.append((label, dest, witnesses))

    if preflight:
        checked = run(["lean", "-j1", "-DwarningAsError=true", "--run", source / "Preflight.lean",
                       js, *[path for _, path, _ in changes]], env)
        expected = [json.dumps(xs, separators=(",", ":")) for _, _, xs in changes]
        check_reports(checked, ["[]", *expected], "unhex preflight")
    else:
        for name, reports in (("HexProof", TABLE), ("CheckedModule", PARSE), ("Unhex", CORRESPONDENCE)):
            proof = out / f"{name}.lean"
            copyfile(source / proof.name, proof)
            target = None if name == "Unhex" else proof.with_suffix(".olean")
            check_reports(kernel(env, out, proof, module=target), reports, name)

        # Re-run the literal byte binding and parser for each altered module.
        prefix = (out / "CheckedModule.lean").read_text().rstrip() + "\n"
        line = prefix.count("\n") + 1
        for label, path, witnesses in changes:
            proof = path.with_name("Broken.lean")
            witness = witnesses[0]
            proof.write_text(prefix + f"example : VsimdCheck.checkByte {witness} = true := by decide_closed_kernel\n")
            refutation(kernel(env, path.parent, proof), proof, line, witness, label)

    return {"fixture": "VsimdHex", "exports": ["unhex"], "mutations": [["unhex", k] for k, _, _ in changes]}
