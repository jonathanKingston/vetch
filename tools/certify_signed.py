"""Direct all-input certificates for signed words in the compact shared backend."""

import re

import certify_direct
from certify_direct import AXIOMS, check_reports

GROUPS = {"SignedBitwise", "SignedCasts", "CheckedBits", "SignedWrapping"}
EDITS = {
    "and_i32": (" & ", " | "),
    "or_i32": (" | ", " & "),
    "xor_i32": (" ^ ", " | "),
    "equal_i32": (" === ", " !== "),
    "i32_to_u32": (" >>> 0;", " >>> 1;"),
    "u32_to_i32": (" | 0;", " | 1;"),
    # Require a variable operand to distinguish the addition from the
    # sum of partial products in the wrapping multiplication.
    "wrapping_add_i32": (" + $", " - $"),
    "wrapping_sub_i32": (" - $", " + $"),
    "wrapping_mul_i32": (" << 16)", " << 15)"),
}
DIRECT = {
    "not_i32": ("[.i32]", " ^ ", " & ", ("wrong",)),
    "shl_i32": ("[.i32, .u32]", " << ", " >>> ", ("wrong", "upper")),
    "shr_i32": ("[.i32, .u32]", " >> ", " >>> ", ("wrong", "upper")),
    "shr_by_i32": ("[.u32, .i32]", " >>> ", " << ", ("wrong", "upper", "negative")),
}
LABELS = {"wrong": "wrong result", "upper": "shift by 32 accepted", "negative": "negative shift accepted"}


def edits(fn, text):
    if fn in EDITS:
        yield fn, "wrong result", edit(fn, text)
        return

    _, old, new, controls = DIRECT[fn]
    if text.count(old) != 1:
        raise AssertionError(f"{fn}: expected one operator")
    yield f"wrong_{fn}", LABELS["wrong"], text.replace(old, new)
    if len(controls) == 1:
        return

    # The shift count's binding identifies its own guards even in a combined module.
    rhs = text.partition(old)[2].partition(";")[0]
    if not re.fullmatch(r"\$\w+", rhs):
        raise AssertionError(f"{fn}: missing shift count binding")
    for key in controls[1:]:
        before, after = (">= 32", ">= 33") if key == "upper" else ("< 0", "< -1")
        clause = f"{rhs} {before}"
        if text.count(clause) != 1:
            raise AssertionError(f"{fn}: expected one {key} count guard")
        yield f"{key}_{fn}", LABELS[key], text.replace(clause, f"{rhs} {after}")


def direct_certificate(fn):
    tys, _, _, _ = DIRECT[fn]
    reduce = "intro x; rfl" if fn == "not_i32" else "intro x y; shift_body y"
    return f"""theorem accepts_{fn} : (entry Actual.program "{fn}" {tys}).isSome = true := by
  decide_closed_kernel
theorem checked_{fn} : {fn}_agreement Actual.program :=
  {fn}_agrees Actual.program accepts_{fn} (by {reduce})
theorem guards_{fn} : RejectsInvalid Actual.program "{fn}" {tys} :=
  checkedGuards accepts_{fn} (by decide)
#print axioms checked_{fn}
#print axioms guards_{fn}
"""


def edit(fn, text):
    old, new = EDITS[fn]
    if text.count(old) != 1:
        raise AssertionError(f"{fn}: expected one signed operation to edit")
    return text.replace(old, new)


def certificate(source, exports, preflight):
    def read(stem):
        if stem in {"Parsed", "Quote", "Preflight"}:
            return certify_direct.template(source, stem, "SignedCheck")
        return (source / f"{stem}.lean.in").read_text()

    direct = any(fn in DIRECT for fn in exports)
    if direct and not all(fn in DIRECT for fn in exports):
        raise AssertionError("mixed signed proof families")
    pieces = [read("Checked")]
    if direct:
        pieces.extend([read("CheckedBits"), read("Samples")])
    if any(fn.startswith("wrapping_") for fn in exports):
        pieces.append(read("Wrapping"))
    pieces.extend(map(read, exports))
    if preflight:
        if direct:
            tests = [(f"{key}_{fn}", fn) for fn in exports for key in DIRECT[fn][3]]
            names = ", ".join(case for case, _ in tests)
            pieces += [f"def selected : List Sample := [{names}]\n", read("Preflight")]
            return "\n".join(pieces), [fn for _, fn in tests]
        pieces += [f"def selected : List Spec := [{', '.join(exports)}]\n", read("Preflight")]
        return "\n".join(pieces), exports

    # Bind the original and every independent edit to the exact parsed file.
    pieces.insert(0, "import Lean\nimport JsCore.Reflect\nimport JsCoreDecide")
    pieces.append(read("Quote"))
    reports = []

    def bind(module, filename):
        pieces.append(read("Parsed").replace("@module@", module).replace("@filename@", filename))
        reports.append(f"{module}.parsed")

    bind("Actual", "actual.mjs")
    if direct:
        pieces.append(read("ShiftBody"))
    for fn in exports:
        if direct:
            pieces.append(direct_certificate(fn))
            reports += [f"checked_{fn}", f"guards_{fn}"]
            for key in DIRECT[fn][3]:
                case = f"{key}_{fn}"
                bind("Wrong_" + case, f"{case}.mjs")
                pieces.append(f"""theorem refused_{case} :
    {case}.refutes Actual.program Wrong_{case}.program = true := by decide_closed_kernel
#print axioms refused_{case}
""")
                reports.append(f"refused_{case}")
            continue
        bind("Wrong_" + fn, f"{fn}.mjs")
        pieces.append(f"""theorem accepts_{fn} : {fn}.accepts Actual.program = true := by decide_closed_kernel
theorem checked_{fn} : {fn}_agreement Actual.program :=
  {fn}_agrees Actual.program accepts_{fn}
theorem guards_{fn} : {fn}.Guarded Actual.program :=
  Spec.guarded accepts_{fn} (by decide)
theorem refused_{fn} : {fn}.refutes Actual.program Wrong_{fn}.program = true := by
  decide_closed_kernel
#print axioms checked_{fn}
#print axioms guards_{fn}
#print axioms refused_{fn}
""")
        reports += [f"checked_{fn}", f"guards_{fn}", f"refused_{fn}"]
    pieces.append("end SignedCheck\n")
    return "\n".join(pieces), [f"'SignedCheck.{item}' {AXIOMS}" for item in reports]


def check(root, bundle, out, emitter, rust_env, fixture, run, kernel, *, preflight):
    return certify_direct.check(root, bundle, out, emitter, rust_env, fixture, run, kernel,
                                preflight=preflight, prefix="Signed", folder="signed_words",
                                edits=edits, certificate=certificate)
