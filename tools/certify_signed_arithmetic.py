"""Direct shared 32-bit arithmetic, selection, comparison and closure certificates."""

from dataclasses import dataclass
import re

import certify_direct

GROUPS = {"ConstArithmetic", "SignedArithmetic", "SignedOrder", "SignedDivision", "SignedPick", "SignedPair",
          "ClosureOnce", "GenericClosure", "CheckedOptions", "CheckedUnsigned", "CheckedDivision",
          "SignedProduct", "CheckedProduct", "SignedUnwrap", "WrappingShifts", "WordNegation"}
NEGATIONS = {"checked_neg_i32", "wrapping_neg_i32", "wrapping_neg_u32"}
UNARY = {"shifted", "masked", "neg_i32", "offset", "sign", "check_unwrap"} | NEGATIONS
CHECKED_UNSIGNED = {"checked_add_u32", "checked_sub_u32", "checked_rem_u32", "checked_mul_u32", "checked_div_u32"}
UNSIGNED = CHECKED_UNSIGNED | {"generic", "masked", "wrapping_neg_u32"}
OPTIONS = CHECKED_UNSIGNED | {"checked_add_i32", "checked_sub_i32", "checked_neg_i32",
                              "checked_div_i32", "checked_mul_i32", "checked"}
SELECTION = {"less_i32", "at_most_i32", "sign", "pick_i32", "make_pair"}
WRAPPING_SHIFTS = {"wrapping_shl_i32", "wrapping_shr_i32"}

# The pinned matcher cannot compile the negative BitVec pattern. The positive
# spelling is the *same* I32 constructor (proved by sign_literal in the kernel).
# Require the exact typed match and leave every arm and expression intact.
SIGN_MATCH = """def sign (value : Std.I32) : Result Std.U32 := do
  match value with
  | (-1)#iscalar => ok 1#u32
  | 0#iscalar => ok 2#u32
  | 1#iscalar => ok 3#u32
  | _ => ok 0#u32
"""


def link_model(text, exports):
    if re.search(r"^\s*(axiom|opaque)\b", text, re.M):
        raise AssertionError("unexpected opaque signed declaration")
    if "sign" in exports:
        if text.count(SIGN_MATCH) != 1:
            raise AssertionError("expected the pinned i32 sign match")
        text = text.replace(SIGN_MATCH, SIGN_MATCH.replace("(-1)#iscalar", "4294967295#iscalar"))
    return text


@dataclass(frozen=True)
class Control:
    name: str
    label: str
    pattern: str
    replacement: str
    args: tuple[int | bool, ...]
    overflow: bool = False


MIN, MAX = -(2**31), 2**31 - 1
UPPER = ("upper", "upper overflow admitted", r" > 0x7fffffff", " > 0x80000000")
LOWER = ("lower", "lower overflow admitted", r" < -0x80000000", " < -2147483649")
# Select the two distinct checked temporaries by operator, before editing
# either guard. At MIN + 3 the subtraction succeeds and the addition fails.
OFFSET = r"( = \$\w+ %s \$\w+;\n\tif \(\$\w+ < )-0x80000000"
CAPTURES = r" = (\$\w+_kernel)\((\$\w+), (\$\w+)\);"
QUOTIENT = r"\((\$\w+) - \1 % (\$\w+)\) / \2 \| 0;"
PICK = r" = (\$\w+_kernel)\((\$\w+), (\$\w+), (\$\w+)\);"
TWICE = r" = \$\w+_kernel\((\$\w+)\);"
FINAL_ADD = r" = \$\w+_checkedAddU32\((\$\w+), \$\w+\);"
CONTROLS = {
    # Overflow in the captured addition, the two doublings and the final
    # addition must all throw. At x = u32::MAX / 5 the result is exact.
    "generic": [
        Control("capture", "capture replaced by input", CAPTURES, r" = \1(\3, \3);", (1, 2**32 - 1), True),
        Control("double", "doublings dropped", TWICE, " = 0;", (2**31, 0), True),
        Control("once", "second doubling dropped", TWICE, r" = \1 * 2;", (2**30, 0), True),
        Control("sum", "final sum dropped", FINAL_ADD, r" = \1;", (858993460, 0), True),
        Control("maximum", "input replaced by capture", CAPTURES, r" = \1(\2, \2);", (858993459, 0)),
    ],
    "make_pair": [
        Control("left", "left field reads right", r'(\["left"\]: \$\w+)\[0\]', r'\1[1]', (-3, 7)),
        Control("right", "right field reads left", r'(\["right"\]: \$\w+)\[1\]', r'\1[0]', (MIN, MAX)),
    ],
    "pick_i32": [
        Control("left", "left argument lost", PICK, r" = \1(\2, \4, \4);", (True, MIN, MAX)),
        Control("right", "right argument lost", PICK, r" = \1(\2, \3, \3);", (False, MIN, MAX)),
    ],
    "shifted": [Control("wrong", "OFFSET changed", " = -7;", " = -6;", (0,)),
                Control(*LOWER, (MIN + 6,), True)],
    "masked": [Control("width", "MASK shift changed", " = 4;", " = 5;", (16,)),
               Control("wrong", "mask made union", " & ", " | ", (2**31,))],
    # The first overflow on either side and products too large for binary64
    # to represent exactly must all be checked before truncation to 32 bits.
    **{fn: [
        Control("wrong", "multiplication made addition", r" \* ", " + ", (-3, 7)),
        Control(*UPPER, (MIN, -1), fn == "mul_i32"),
        Control(*LOWER, (-715827883, 3), fn == "mul_i32"),
        Control("rounded", "product truncated before bounds check", r" \* (\$\w+) \+ 0;",
                r" * \1 | 0;", (MAX, MAX), fn == "mul_i32"),
    ] for fn in ("mul_i32", "checked_mul_i32", "checked")},
    "check_unwrap": [
        Control("ignored", "Err ignored", r"(const \$\w+ = )\$\w+\((\$\w+)\);\n(\tconst \$\w+ = \$\w+;)",
                r"\1void 0;\n\3", (-1,)),
        Control("lost", "Ok returns zero", r"return \$\w+;", "return 0;", (7,)),
    ],
    "div_i32": [
        Control("floor", "negative dividend rounded down", QUOTIENT, r"\1 >> 1;", (-7, 2)),
        Control("sign", "negative divisor replaced by remainder", QUOTIENT, r"\1 % \2 | 0;", (7, -3)),
        Control("zero", "zero divisor returns a word", r"if \((\$\w+) === 0 \|\| ",
                r"if (\1 === 0) { return 0; } else {}\n\tif (", (7, 0)),
        Control("minimum", "MIN divided by minus one admitted",
                r" \|\| \$\w+ === -0x80000000 && \$\w+ === -1\)", ")", (MIN, -1), True),
    ],
    "add_i32": [Control("wrong", "addition made subtraction", r" \+ ", " - ", (-3, 2)),
                Control(*UPPER, (MAX, 1), True)],
    "sub_i32": [Control("wrong", "subtraction made addition", " - ", " + ", (5, 3)),
                Control(*LOWER, (MIN, 1), True)],
    "neg_i32": [Control("wrong", "negation omitted", " - ", " + ", (-3,)),
                Control(*UPPER, (MIN,), True)],
    "offset": [Control("wrong", "wrong final offset", " = -7;", " = -6;", (0,)),
               Control("first", "first underflow admitted", OFFSET % "-", r"\1-2147483649", (MIN + 2,), True),
               Control("second", "second underflow admitted", OFFSET % r"\+", r"\1-2147483656", (MIN + 3,), True)],
    "less_i32": [Control("wrong", "less made inclusive", " < ", " <= ", (-1, -1))],
    "at_most_i32": [Control("wrong", "at most made strict", " <= ", " < ", (-1, -1))],
    "sign": [Control("negative", "wrong negative pattern", " = -1;", " = -2;", (-1,)),
             Control("positive", "wrong positive result", " = 3;", " = 4;", (1,))],
    # Option overflow returns a normal result, never an overflow exception.
    # Change both the arithmetic and a boundary that affects the public value.
    "checked_add_i32": [Control("wrong", "addition made subtraction", r" \+ ", " - ", (-3, 2)),
                        Control(*UPPER, (MAX, 1))],
    "checked_sub_i32": [Control("wrong", "subtraction made addition", " - ", " + ", (MAX, -1)),
                        Control(*LOWER, (MIN, 1))],
    "checked_add_u32": [Control("wrong", "addition made subtraction", r"( = \$\w+) \+ (\$\w+;)",
                                r"\1 - \2", (2**32 - 1, 1)),
                        Control("upper", "maximum rejected", " > 0xffffffff", " > 0xfffffffe", (2**32 - 1, 0))],
    "checked_sub_u32": [Control("wrong", "subtraction made addition", " - ", " + ", (0, 1)),
                        Control("lower", "one rejected", r" < 0 \?", " < 2 ?", (1, 0))],
    "checked_rem_u32": [
        Control("swap", "remainder operands swapped", r"(\$\w+) % (\$\w+)", r"\2 % \1", (17, 5)),
        Control("zero", "zero divisor produces one", r" === 0 \? null :", ' === 0 ? { ["value"]: 1 } :', (7, 0)),
    ],
    "checked_div_u32": [
        Control("swap", "quotient operands swapped",
                r"(\$\w+) === 0 \? \1 : \(\1 - \1 % (\$\w+)\) / \2",
                r"\2 === 0 ? \2 : (\2 - \2 % \1) / \1", (17, 5)),
        Control("zero", "zero divisor produces one", r" === 0 \? null :", ' === 0 ? { ["value"]: 1 } :', (7, 0)),
    ],
    "checked_div_i32": [
        Control("swap", "signed quotient operands swapped", r"\((\$\w+) - \1 % (\$\w+)\) / \2 \| 0",
                r"(\2 - \2 % \1) / \1 | 0", (-7, 3)),
        Control("overflow", "minimum divided by minus one admitted", " === -1 ", " === -2 ", (MIN, -1)),
        Control("zero", "wrong zero divisor fallback", " = 7;", " = 8;", (7, 0)),
    ],
    "checked_mul_u32": [
        Control("wrong", "multiplication made addition", r" \* ", " + ", (3, 7)),
        Control("upper", "maximum product rejected", " > 0xffffffff", " > 0xfffffffe", (65535, 65537)),
        Control("large", "rounded overflow produces one", r" > 0xffffffff \? null :",
                ' > 0xffffffff ? { ["value"]: 1 } :', (2**32 - 1, 2**32 - 1)),
    ],
    "checked_neg_i32": [
        Control(*UPPER, (MIN,)),
        Control("reject", "maximum result rejected", " > 0x7fffffff", " > 0x7ffffffe", (MIN + 1,)),
    ],
    "wrapping_neg_i32": [
        Control("wrong", "subtraction made addition", " - ", " + ", (-3,)),
        Control("bit", "signed result made odd", r" \| 0;", " | 1;", (MIN,)),
    ],
    "wrapping_neg_u32": [
        Control("wrong", "subtraction made addition", " - ", " + ", (2**32 - 1,)),
        Control("start", "start at one", " = 0;", " = 1;", (0,)),
    ],
    "wrapping_shl_i32": [
        Control("wrong", "left shift made logical right", " << ", " >>> ", (-3, 33)),
        Control("mask", "count masked to four bits", " = 31;", " = 15;", (1, 2**32 - 1)),
    ],
    "wrapping_shr_i32": [
        Control("wrong", "arithmetic shift made logical", " >> ", " >>> ", (-3, 33)),
        Control("mask", "count masked to four bits", " = 31;", " = 15;", (MIN, 2**32 - 1)),
    ],
    "once": [Control("swapped", "captures swapped", CAPTURES, r" = \1(\3, \2);", (5, 2)),
             Control("repeated", "second capture lost", CAPTURES, r" = \1(\2, \2);", (MAX, -1), True)],
}


CONTROLS["checked"].append(Control("fallback", "changed unwrap_or default", " = -1;", " = 0;", (MAX, MAX)))


def edits(fn, text):
    targets = ((f"{c.name}_{fn}", c.label, c.pattern, c.replacement) for c in CONTROLS[fn])
    return certify_direct.edit_export(fn, text, targets)


def input_types(fn):
    if fn == "pick_i32":
        return ("bool", "i32", "i32")
    if fn in WRAPPING_SHIFTS:
        return ("i32", "u32")
    ty = "u32" if fn in UNSIGNED else "i32"
    return (ty,) if fn in UNARY else (ty, ty)


def sample(fn, case, control):
    args_by_type = [(ty, str(x).lower()) for ty, x in zip(input_types(fn), control.args, strict=True)]
    inputs = ", ".join(f".bool {x}" if ty == "bool" else f".num ({x})" for ty, x in args_by_type)
    mk = {"u32": "U32.ofNatCore", "i32": "I32.ofIntCore"}
    args = " ".join(x if ty == "bool" else f"({mk[ty]} ({x}) (by decide))" for ty, x in args_by_type)
    rust = f"(SignedModel.{fn} {args})"
    if control.overflow:
        if fn == "generic":
            proof = "(by rw [generic_source, tryWord]; rfl)"
        elif fn == "shifted":
            proof = "(by unfold SignedModel.shifted SignedModel.OFFSET; rfl)"
        elif fn == "offset":
            proof = "(by rw [offset_source]; rfl)"
        elif fn == "div_i32":
            proof = "(by simp [SignedModel.div_i32, HDiv.hDiv, IScalar.div, I32.min_eq])"
        elif fn == "mul_i32":
            product = control.args[0] * control.args[1]
            proof = (f"(by change IScalar.tryMk .I32 ({product}) = .fail .integerOverflow; "
                     "simp [IScalar.tryMk, IScalar.tryMkOpt])")
        elif fn == "sub_i32":
            proof = "rfl"
        else:
            proof = ("(by change IScalar.tryMk .I32 2147483648 = .fail .integerOverflow; "
                     "simp [IScalar.tryMk, IScalar.tryMkOpt])")
        expected = f"overflow {rust} {proof}"
    elif fn == "make_pair":
        expected = f"pair (fun x => x.left.val) (fun x => x.right.val) {rust}"
    elif fn == "check_unwrap" and control.name == "ignored":
        expected = (f"panics {rust} (by simp [SignedModel.check_unwrap, SignedModel.check, "
                    "core.result.Result.unwrap, I32.ofIntCore])")
    elif fn == "div_i32" and control.name == "zero":
        expected = f"zeroDivisor {rust} rfl"
    elif fn in {"less_i32", "at_most_i32", "checked_sub_i32", "checked_neg_i32"}:
        expected = f"boolean {rust}"
    else:
        ty = "U32" if fn == "sign" or fn in UNSIGNED else "I32"
        expected = f"word (fun x : {ty} => x.val) {rust}"
    private = "true" if fn in OPTIONS else "false"
    return f'def {case} : Sample :=\n  ⟨"{fn}", [{inputs}], {expected}, {private}⟩\n'


def certificate(source, exports, preflight):
    def read(stem):
        if stem in {"checked_mul_i32", "checked"}:
            fallback = "7#i32" if stem == "checked_mul_i32" else "(-1)#i32"
            unwrap = "" if stem == "checked_mul_i32" else ", core.option.Option.unwrap_or"
            return (read("CheckedProduct").replace("@fn@", stem)
                    .replace("@fallback@", fallback).replace("@unwrap@", unwrap))
        if stem in {"Parsed", "Quote", "Preflight"}:
            return certify_direct.template(source, stem, "SignedCheck")
        return (source / f"{stem}.lean.in").read_text()

    if preflight:
        pieces = ["""import SignedSource
import JsCoreParse
set_option maxRecDepth 4096
set_option Aeneas.customDoElab false
namespace SignedCheck
open Aeneas Aeneas.Std JsCore"""]
    else:
        pieces = ["import Lean\nimport JsCore.Reflect\nimport JsCoreDecide",
                  read("Checked"), read("CheckedBits")]
        if set(exports) - SELECTION - {"generic"}:
            pieces.append(read("Arithmetic"))
        if {"div_i32", "checked_div_i32"}.intersection(exports):
            pieces.append(read("Division"))
        if {"mul_i32", "checked_mul_i32", "checked"}.intersection(exports):
            pieces.append(read("Product"))
        if OPTIONS.intersection(exports) or "check_unwrap" in exports:
            pieces.append(read("CheckedOptions"))
        if WRAPPING_SHIFTS.intersection(exports):
            pieces.append(read("WrappingShifts"))
        if NEGATIONS.intersection(exports) - {"checked_neg_i32"}:
            pieces.append(read("WrappingNeg"))
    if "generic" in exports:
        pieces.append(read("GenericSource"))
    pieces.append(read("Samples"))
    if "offset" in exports:
        pieces.append(read("OffsetSource"))
    tests = [(fn, f"{c.name}_{fn}", c) for fn in exports for c in CONTROLS[fn]]
    pieces.extend(sample(*test) for test in tests)
    if preflight:
        names = ", ".join(case for _, case, _ in tests)
        pieces += [f"def selected : List Sample := [{names}]\n", read("Preflight")]
        return "\n".join(pieces), [fn for fn, _, _ in tests]

    reports = []

    def bind(module, filename):
        pieces.append(read("Parsed").replace("@module@", module).replace("@filename@", filename))
        reports.append(f"{module}.parsed")

    pieces.append(read("Quote"))
    bind("Actual", "actual.mjs")
    for fn in exports:
        tys = "[" + ", ".join(f".{ty}" for ty in input_types(fn)) + "]"
        pieces.append(f"""theorem accepts_{fn} : (entry Actual.program "{fn}" {tys}).isSome = true := by
  decide_closed_kernel
{read(fn)}
theorem guards_{fn} : RejectsInvalid Actual.program "{fn}" {tys} :=
  checkedGuards accepts_{fn} (by decide)
#print axioms checked_{fn}
#print axioms guards_{fn}
""")
        reports += [f"checked_{fn}", f"guards_{fn}"]
    for fn, case, control in tests:
        bind("Wrong_" + case, f"{case}.mjs")
        reduce = f"  unfold {case}\n  rw [offset_source]\n" if fn == "offset" and not control.overflow else ""
        if fn == "generic" and not control.overflow:
            reduce = f"  unfold {case}\n  rw [generic_source, tryWord]\n"
        if fn == "check_unwrap" and control.name == "lost":
            reduce = (f"  unfold {case}\n  simp [SignedModel.check_unwrap, SignedModel.check, "
                      "core.result.Result.unwrap, I32.ofIntCore]\n")
        if fn == "masked":
            reduce = f"  unfold {case}\n  rw [masked_source]\n"
        if fn == "div_i32" and not control.overflow and control.name != "zero":
            # IScalar.min is irreducible. Expose its proved i32 value before
            # kernel reduction of the success witness and both JS programs.
            reduce = (f"  unfold {case}\n  simp only [SignedModel.div_i32, HDiv.hDiv, IScalar.div,\n"
                      "    IScalar.min_IScalarTy_I32_eq, I32.min_eq]\n")
        if fn == "checked_neg_i32":
            reduce = (f"  unfold {case}\n  simp only [SignedModel.checked_neg_i32, "
                      "SignedModel.core.num.I32.checked_neg, AeneasCheckedNeg.checkedWord, Aeneas.Std.lift, bind_ok]\n")
        elif fn == "checked_div_i32":
            reduce = (f"  unfold {case}\n  simp only [SignedModel.checked_div_i32, Aeneas.Std.lift, bind_ok, "
                      "I32.checked_div, core.num.checked_div_IScalar, IScalar.div, "
                      "IScalar.min_IScalarTy_I32_eq, I32.min_eq]\n")
        elif fn in OPTIONS:
            # Unfold the extracted lift/bind with Aeneas's bind_ok theorem
            # before evaluating the concrete public-result comparison.
            reduce = f"  unfold {case}\n  simp only [SignedModel.{fn}, Aeneas.Std.lift, bind_ok]\n"
        pieces.append(f"""theorem refused_{case} :
    {case}.refutes Actual.program Wrong_{case}.program = true := by
{reduce}  decide_closed_kernel
#print axioms refused_{case}
""")
        reports.append(f"refused_{case}")
    pieces.append("end SignedCheck\n")
    return "\n".join(pieces), [f"'SignedCheck.{item}' {certify_direct.AXIOMS}" for item in reports]


def check(root, bundle, out, emitter, rust_env, fixture, run, kernel, *, preflight):
    def linked(text, exports):
        if fixture[0] == "WordNegation":
            text = run(["node", root / "tools/signed_words/bind_negation.mjs", out / "SignedSource.lean",
                        out / "SignedSource.llbc", *exports], rust_env).stdout
        return link_model(text, exports)

    return certify_direct.check(root, bundle, out, emitter, rust_env, fixture, run, kernel,
                                preflight=preflight, prefix="Signed", folder="signed_words",
                                edits=edits, certificate=certificate, link_model=linked)
