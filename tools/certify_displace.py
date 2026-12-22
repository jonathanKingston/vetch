"""Check the full phf_shared::displace module, including its private Wrapping<u32> calls."""

import os
import re
from shutil import copyfile

from certify_direct import AXIOMS, check_reports, template

FIXTURE = ("PhfDisplace", None, "phf_shared", "DisplaceModel", ["displace"])
METHODS = {
    op: f"core.num.wrapping.WrappingU32.Insts.CoreOpsArith{op}WrappingU32WrappingU32.{op.lower()}"
    for op in ("Add", "Mul")
}


def validate_external(text):
    """Pin both trait identities, operands and result before installing the two definitions."""
    rust = "core::num::wrapping::Wrapping<u32>"
    lean = "core.num.wrapping.Wrapping Std.U32"
    expected = " ".join(
        f'@[rust_fun "core::num::wrapping::{{core::ops::arith::{op}<{rust}, {rust}, {rust}>}}::{op.lower()}"] '
        f"axiom {name} : {lean} → {lean} → Result ({lean})"
        for op, name in METHODS.items()
    )
    declarations = re.sub(r"/-.*?-/", "", text, flags=re.S)
    normalized = " ".join(declarations.split())
    if normalized.count("axiom ") != 2 or normalized.partition("open DisplaceModel ")[2] != expected:
        raise AssertionError("expected only the external Wrapping<u32> Add and Mul contracts")


def edits(text):
    """Preserve the wrappers, but perturb each limb, addition and the final truncation."""
    for name, old, replacement in (
        ("low", " & 65535)", " & 65534)"),
        ("high", " << 16)", " << 15)"),
    ):
        if text.count(old) != 1:
            raise AssertionError(f"expected a unique {name} limb")
        yield name, text.replace(old, replacement)
    adds = list(re.finditer(r"\$\w+ (\+) \$\w+( >>> 0);", text))
    if len(adds) != 2:
        raise AssertionError("expected two Wrapping<u32> additions")
    for name, site, group, replacement in (
        ("offset", adds[0], 1, "-"),
        ("sum", adds[1], 1, "-"),
        ("wrap", adds[1], 2, ""),
    ):
        start, end = site.span(group)
        yield name, text[:start] + replacement + text[end:]


def certificate(source, cases, preflight):
    def read(name):
        return template(source, name, "DisplaceCheck")

    proof = (source / "Checked.lean.in").read_text()
    if preflight:
        samples = """
structure Sample where
  exported : String
  accepts : Program → Bool
  refutes : Program → Program → Bool

def selected : List Sample := [
""" + ",\n".join(f'  ⟨"{case}", accepts, refutes⟩' for case in cases) + "]\n"
        return proof + samples + read("Preflight"), list(cases)

    parts = ["import Lean\nimport JsCore.Reflect\nimport JsCoreDecide", proof, read("Quote")]
    reports = []
    for name in METHODS.values():
        parts.append(f"#print axioms {name}")
        reports.append(f"'{name}' depends on axioms: [propext, Quot.sound]")

    def bind(module, filename):
        parts.append(read("Parsed").replace("@module@", module).replace("@filename@", filename))
        reports.append(f"'DisplaceCheck.{module}.parsed' {AXIOMS}")

    bind("Actual", "phf_shared.mjs")
    parts.append("""theorem matched : accepts Actual.program = true := by decide_closed_kernel
theorem checked : Agrees Actual.program := agrees matched
theorem guarded : Guards Actual.program := guards matched
#print axioms checked
#print axioms guarded
""")
    reports.extend(f"'DisplaceCheck.{name}' {AXIOMS}" for name in ("checked", "guarded"))
    for case in cases:
        bind("Wrong_" + case, case + ".mjs")
        parts.append(f"""theorem refused_{case} : refutes Actual.program Wrong_{case}.program = true := by
  simp only [refutes, model]
  decide_closed_kernel
#print axioms refused_{case}
""")
        reports.append(f"'DisplaceCheck.refused_{case}' {AXIOMS}")
    parts.append("end DisplaceCheck\n")
    return "\n".join(parts), reports


def check(root, bundle, out, run, kernel, *, preflight):
    name, _, package, namespace, exports = FIXTURE
    source = root / "tools/phf-displace"
    out = out.resolve()
    model = out / name
    model.mkdir()
    run([bundle / "aeneas", "-backend", "lean", "-split-files", "-dest", model,
         "-namespace", namespace, out / f"{name}.llbc"])
    validate_external((model / "FunsExternal_Template.lean").read_text())
    copyfile(source / "FunsExternal.lean", model / "FunsExternal.lean")
    env = dict(os.environ, LEAN_PATH=str(out) + os.pathsep + os.environ.get("LEAN_PATH", ""))
    for mod in ("Types", "FunsExternal", "Funs"):
        path = model / f"{mod}.lean"
        check_reports(kernel(env, out, path, module=path.with_suffix(".olean")), [], mod)

    js = out / f"{package}.mjs"
    cases = dict(edits(js.read_text()))
    for case, changed in cases.items():
        (out / f"{case}.mjs").write_text(changed)
    proof = out / "DisplaceCheck.lean"
    contents, expected = certificate(source, cases, preflight)
    proof.write_text(contents)
    if preflight:
        result = run(["lean", "-j1", "-DwarningAsError=true", "--run", proof, js,
                      *(out / f"{case}.mjs" for case in cases)], env)
    else:
        result = kernel(env, out, proof)
    check_reports(result, expected, name)
    return {"fixture": name, "exports": exports, "mutations": [["displace", case] for case in cases]}
