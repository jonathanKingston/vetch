"""Check the exact pop_twice export against Aeneas, including checked arithmetic."""

import re

import certify_direct

GROUPS = {"CollectionPop"}

# The translated loop and its caller remain untouched. Only the standard Vec.pop
# declaration is opaque in this extraction. Aeneas models a Vec by its contents,
# with no observable allocator or capacity in this local Vec<u32> example.
POP = """axiom alloc.vec.Vec.pop
  {T : Type _} (A : Type _) :
  alloc.vec.Vec T → Result ((Option T) × (alloc.vec.Vec T))
"""
LINKED = """def alloc.vec.Vec.pop
  {T : Type _} (A : Type _) (v : alloc.vec.Vec T) :
  Result ((Option T) × (alloc.vec.Vec T)) :=
  .ok (v.val.getLast?, alloc.vec.Vec.from v.val.dropLast (by
    rw [List.length_dropLast]
    exact Nat.le_trans (Nat.sub_le _ _) v.property))
"""


def link_model(text, exports):
    if exports != ["pop_twice"] or text.count("\npublic import Aeneas\n") != 1:
        raise AssertionError("unexpected pop model")
    if text.count(POP) != 1:
        raise AssertionError("expected one pinned declaration of alloc.vec.Vec.pop")
    linked = text.replace(POP, LINKED)
    if re.search(r"^\s*(axiom|opaque)\b", linked, re.M):
        raise AssertionError("unexpected opaque pop declaration")
    return linked


# Every mutant must return a concrete wrong number. A thrown exception, parse
# failure, unmodelled expression or interpreter fuel exhaustion never suffices.
CONTROLS = {
    "order": ("reversed pop order", r"return (\$\w+_block)\((\$\w+), (\$\w+)\);",
              r"return \1(\3, \2);", 1, 2),
    "radix": ("wrong multiplier", r" = 10;", " = 11;", 1, 2),
    "product": ("ignored multiplication overflow",
                r'(\$\w+_product > 0xffffffff\) \{\s*)throw new Error\("Rust panic"\);',
                r"\1return 0;", 0, 429496730),
    "sum": ("ignored addition overflow",
            r'(\$\w+_sum > 0xffffffff\) \{\s*)throw new Error\("Rust panic"\);',
            r"\1return 0;", 6, 429496729),
}


def edits(fn, text):
    if fn != "pop_twice":
        raise AssertionError(f"unexpected pop export {fn}")
    for case, (label, pattern, replacement, _, _) in CONTROLS.items():
        changed, count = re.subn(pattern, replacement, text)
        if count != 1 or changed == text:
            raise AssertionError(f"{fn}: expected one edit for {label}")
        yield case, label, changed


def certificate(source, exports, preflight):
    def read(stem):
        if stem in {"Parsed", "Quote", "Preflight"}:
            return certify_direct.template(source, stem, "PopCheck")
        return (source / f"{stem}.lean.in").read_text()

    pieces = [read("Samples")]
    for case, (_, _, _, a, b) in CONTROLS.items():
        pieces.append(f"def sample_{case} : Sample := ⟨{a}#u32, {b}#u32⟩")
    if preflight:
        samples = ", ".join(f"sample_{case}" for case in CONTROLS)
        pieces += [f"def selected : List Sample := [{samples}]\n", read("Preflight")]
        return "\n".join(pieces), exports * len(CONTROLS)

    pieces.insert(0, "import Lean\nimport JsCore.Reflect\nimport JsCoreDecide\nimport JsCoreSymSound")
    pieces.extend([read("Quote"), read("Model")])
    reports = []

    def bind(module, filename):
        pieces.append(read("Parsed").replace("@module@", module).replace("@filename@", filename))
        reports.append(f"{module}.parsed")

    bind("Actual", "actual.mjs")
    pieces.append(read("Checked"))
    for name in ("checked_pop_twice", "guards_pop_twice"):
        pieces.append(f"#print axioms {name}")
        reports.append(name)
    for case in CONTROLS:
        bind("Wrong_" + case, f"{case}.mjs")
        pieces.append(f"""theorem refused_{case} :
    sample_{case}.refutes Actual.program Wrong_{case}.program
      (PopModel.pop_twice sample_{case}.a sample_{case}.b) = true := by
  rw [model]
  decide_closed_kernel
#print axioms refused_{case}
""")
        reports.append(f"refused_{case}")
    pieces.append("end PopCheck\n")
    return "\n".join(pieces), [f"'PopCheck.{item}' {certify_direct.AXIOMS}" for item in reports]


def check(root, bundle, out, emitter, rust_env, fixture, run, kernel, *, preflight):
    return certify_direct.check(root, bundle, out, emitter, rust_env, fixture, run, kernel,
                                preflight=preflight, prefix="Pop", folder="collection_pop",
                                edits=edits, certificate=certificate, link_model=link_model)
