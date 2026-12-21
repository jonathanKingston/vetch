"""Compare Oxc's two complete truth tables with shared JavaScript.

The generated Aeneas functions are unchanged. The external Rust cold-path
hint is modeled explicitly as returning unit without observable effects.
"""

import os
from pathlib import Path
import re
from shutil import copyfile

from certify_vsimd import AXIOMS, check_reports
from test_validation import require_rejection

FIXTURE = ("OxcHints", None, "oxc-hints", "HintModel.branch_hints", ["likely", "unlikely"])
PARSE = ["'HintCheck.exact_file' does not depend on any axioms", f"'HintCheck.parses' {AXIOMS}"]
REPORTS = ["'core.hint.cold_path' depends on axioms: [propext, Quot.sound]", *PARSE,
           *(f"'HintCheck.{fn}_correct' {AXIOMS}" for fn in FIXTURE[4])]
EXTERNAL = '@[rust_fun "core::hint::cold_path"] axiom core.hint.cold_path : Result Unit'


def prepare(bundle, source, out, run, kernel):
    model = out / "OxcHints"
    model.mkdir()
    run([bundle / "aeneas", "-backend", "lean", "-split-files", "-dest", model,
         "-namespace", "HintModel", out / "OxcHints.llbc"])
    template = (model / "FunsExternal_Template.lean").read_text()
    if [s for s in template.splitlines() if "axiom " in s] != [EXTERNAL]:
        raise AssertionError("expected only the external Rust cold_path hint")
    copyfile(source / "FunsExternal.lean", model / "FunsExternal.lean")
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ.get("LEAN_PATH", ""))
    for name in ("Types", "FunsExternal", "Funs"):
        path = model / f"{name}.lean"
        check_reports(kernel(env, out, path, module=path.with_suffix(".olean")), [], name)
    return env


def edits(text, exports):
    # Change only the branch containing the hint. Keep the parser and guard intact.
    for fn, value, wrong, old in (
        ("likely", "false", "true", "return $s12_value;"),
        ("unlikely", "true", "false", "return $s20_value;"),
    ):
        if fn in exports:
            if text.count(old) != 1:
                raise AssertionError(f"{fn}: expected one cold branch")
            yield fn, value, text.replace(old, f"return {wrong};")


def refutation(result, path, line, fn, value):
    diagnostic = require_rejection(result, f"{fn} {value}")
    error = re.search(r"^(.+?\.lean):(\d+):\d+: error:", diagnostic, re.M)
    prop = f'decide (HintCheck.observed "{fn}" {value} = some {value}) = true'
    expected = ("(kernel) application type mismatch id (Eq.refl true) "
                f"argument has type true = true but function has type {prop} → {prop}")
    if (not error or Path(error[1]).resolve() != path.resolve() or int(error[2]) != line
            or diagnostic[:error.start()].splitlines() != PARSE
            or " ".join(diagnostic[error.end():].split()) != expected):
        raise AssertionError(f"{fn}: expected a failed cold-branch result at {value}\n{diagnostic}")


def check(root, bundle, out, run, kernel, exports, *, preflight):
    out = out.resolve()
    source = root / "tools/oxc-hints"
    env = prepare(bundle, source, out, run, kernel)
    js = out / "oxc-hints.mjs"
    changes = []
    for fn, value, text in edits(js.read_text(), exports):
        dest = out / fn / js.name
        dest.parent.mkdir()
        dest.write_text(text)
        changes.append((fn, value, dest))

    if preflight:
        result = run(["lean", "-j1", "-DwarningAsError=true", "--run", source / "Preflight.lean",
                      js, *[path for _, _, path in changes]], env)
        check_reports(result, ["[]", *(f"[{fn} {v}]" for fn, v, _ in changes)], "OxcHints preflight")
    else:
        proof = out / "BranchHints.lean"
        copyfile(source / proof.name, proof)
        check_reports(kernel(env, out, proof), REPORTS, "OxcHints")
        prefix = (proof.read_text().split("open HintModel")[0]
                  + "end HintCheck\n#print axioms HintCheck.exact_file\n#print axioms HintCheck.parses\n")
        for fn, value, dest in changes:
            broken = dest.with_name("Broken.lean")
            goal = f'HintCheck.observed "{fn}" {value} = some {value}'
            broken.write_text(prefix + f"example : {goal} := by decide_closed_kernel\n")
            refutation(kernel(env, dest.parent, broken), broken, prefix.count("\n") + 1, fn, value)

    return {"fixture": "OxcHints", "exports": exports,
            "mutations": [[fn, f"cold branch at {value}"] for fn, value, _ in changes]}
