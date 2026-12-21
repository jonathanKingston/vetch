"""Direct Aeneas and JsCore certificates for borrowed and owned text."""

import re

import certify_direct

GROUPS = {"CollectionText"}

# The pinned Aeneas model leaves these standard-library methods opaque.
# Match complete declarations and the exact dependency set for the selected
# roots. Bind just these declarations, preserving all translated function bodies.
DISPLAY = "Str.Insts.CoreFmtDisplay.fmt"
RENDER = "alloc.string.ToString.Blanket.to_string"
OWN = "Str.Insts.AllocBorrowToOwnedString.to_owned"
CLONE = "alloc.string.String.Insts.CoreCloneClone.clone"
BORROW = "alloc.string.String.Insts.CoreOpsDerefDerefStr.deref"
ADD = "alloc.string.String.Insts.CoreOpsArithAddShared0StrString.add"
SAME = "Str.Insts.CoreCmpPartialEqStr.eq"
EQUAL = "alloc.string.String.Insts.CoreCmpPartialEqString.eq"
EMPTY = "core.str.Str.is_empty"
FALLBACK = "core.option.Option.unwrap_or_else"

USES = {
    "copies": {DISPLAY, RENDER, OWN, CLONE, BORROW, ADD},
    "different": {DISPLAY, RENDER, EQUAL},
    "same": {SAME},
    "shout": {DISPLAY, RENDER, EMPTY, ADD, FALLBACK},
}

# As for format!, the display instance is passed but its Formatter never
# executes. Only the standard str instance may reach to_string in these roots.
EXTERNALS = {
    DISPLAY: ("""
  :
  Str → core.fmt.Formatter → Result ((core.result.Result Unit
    core.fmt.Error) × core.fmt.Formatter)""", "AeneasFormat.unwritten"),
    RENDER: ("""
  {T : Type _} (corefmtDisplayInst : core.fmt.Display T) : T → Result String""",
             "AeneasBorrowedText.toOwned"),
    OWN: (" : Str → Result String", "AeneasBorrowedText.toOwned"),
    CLONE: (" : String → Result String", "Result.ok"),
    BORROW: ("\n  : String → Result Str", "AeneasBorrowedText.borrowOwned"),
    ADD: ("\n  : String → Str → Result String",
          "fun a b => do\n    let s ← AeneasBorrowedText.toOwned b\n    .ok (a ++ s)"),
    SAME: (" : Str → Str → Result Bool", "fun x y => .ok (decide (x = y))"),
    EQUAL: ("\n  : String → String → Result Bool", "fun x y => .ok (decide (x = y))"),
    EMPTY: (" : Str → Result Bool", "AeneasBorrowedText.isEmpty"),
    FALLBACK: ("""
  {T : Type _} {F : Type _} (opsfunctionFnOnceFTupleTInst :
  core.ops.function.FnOnce F Unit T) :
  Option T → F → Result T""", """fun value fallback =>
    match value with
    | some x => .ok x
    | none => opsfunctionFnOnceFTupleTInst.call_once fallback ()"""),
}


def link_model(text, exports):
    header = "\npublic import Aeneas\n"
    if text.count(header) != 1:
        raise AssertionError("unexpected collection model header")
    required = set().union(*(USES[fn] for fn in exports))
    if RENDER in required:
        calls = re.findall(rf"(?<!axiom ){re.escape(RENDER)}\s+(\S+)", text)
        if set(calls) != {"Str.Insts.CoreFmtDisplay"} or text.count(RENDER) != len(calls) + 1:
            raise AssertionError("expected only standard str Display calls")
    for name in sorted(required):
        signature, body = EXTERNALS[name]
        opaque = f"axiom {name}{signature}\n"
        if text.count(opaque) != 1:
            raise AssertionError(f"expected one pinned declaration of {name}")
        if name == RENDER:
            signature = " (_ : core.fmt.Display Str) : Str → Result String"
        text = text.replace(opaque, f"def {name}{signature} :=\n  {body}\n")
    if re.search(r"^\s*(axiom|opaque)\b", text, re.M):
        raise AssertionError("unexpected opaque collection declaration")
    return text.replace(header, header + "public import AeneasFormat\n")


# Each independent edit runs against the unmodified module. Restrict it to the
# resolved wrapper's callee so copies and shout can both use + in one module.
CONTROLS = {
    "copies": [("once", "second copy omitted", r" \+ \$\w+;", ' + "";', ("a",))],
    "different": [("equal", "inequality reversed", " !== ", " === ", ("a", "b"))],
    "same": [("unequal", "equality reversed", " === ", " !== ", ("a", "a"))],
    "shout": [("fallback", "wrong empty fallback", '"empty"', '"other"', ("",)),
              ("suffix", "wrong nonempty suffix", '"!"', '"?"', ("a",))],
}


def edits(fn, text):
    def unique(pattern):
        matches = list(re.finditer(pattern, text, re.M))
        if len(matches) != 1:
            raise AssertionError(f"{fn}: expected one match for {pattern}")
        return matches[0]

    entry = unique(r"^export \{ (\$\w+) as " + re.escape(fn) + r" \};$")[1]

    def function(name):
        return unique(r"^function " + re.escape(name) + r"\([^)]*\) \{\n((?:\t.*\n)+)\}$")

    calls = re.findall(r"\breturn (\$\w+)\(", function(entry)[1])
    if len(calls) != 1:
        raise AssertionError(f"{fn}: expected one wrapper call")
    block = function(calls[0])
    for case, label, pattern, replacement, _ in CONTROLS[fn]:
        body, count = re.subn(pattern, replacement, block[1])
        if count != 1 or body == block[1]:
            raise AssertionError(f"{fn}: expected one edit for {label}")
        yield case, label, text[:block.start(1)] + body + text[block.end(1):]


def certificate(source, exports, preflight):
    def read(stem):
        if stem in {"Parsed", "Quote", "Preflight"}:
            return certify_direct.template(source, stem, "CollectionCheck")
        return (source / f"{stem}.lean.in").read_text()

    pieces = [read("Samples")]
    tests = [(case, fn, args) for fn in exports for case, _, _, _, args in CONTROLS[fn]]
    for case, fn, args in tests:
        inputs = ", ".join(f'.str "{s}"' for s in args)
        rust = " ".join(f'(toStr "{s}")' for s in args)
        encode = ".bool" if fn in {"same", "different"} else ".str"
        pieces.append(f"""def sample_{case} : Sample :=
  ⟨"{fn}", [{inputs}], expected {encode} (CollectionModel.{fn} {rust})⟩
""")
    if preflight:
        samples = ", ".join(f"sample_{case}" for case, _, _ in tests)
        pieces += [f"def selected : List Sample := [{samples}]\n", read("Preflight")]
        return "\n".join(pieces), [fn for _, fn, _ in tests]

    # Only the all-input proof needs the decoded-byte lemma from the maps checker.
    pieces.insert(0, "import Lean\nimport JsCore.Reflect\nimport JsCoreDecide\nimport AeneasJsCoreMaps")
    pieces.extend([read("Checked"), *map(read, exports), read("Quote"), read("Exports")])
    reports = []

    def bind(module, filename):
        pieces.append(read("Parsed").replace("@module@", module).replace("@filename@", filename))
        reports.append(f"{module}.parsed")

    bind("Actual", "actual.mjs")
    for fn in exports:
        pieces.append(read(f"checked_{fn}"))
        for theorem in (f"checked_{fn}", f"guards_{fn}"):
            pieces.append(f"#print axioms {theorem}")
            reports.append(theorem)
    for case, fn, args in tests:
        bind("Wrong_" + case, f"{case}.mjs")
        valid = " ".join(f'(decoded "{s}")' for s in args)
        pieces.append(f"""theorem refused_{case} :
    sample_{case}.refutes Actual.program Wrong_{case}.program = true := by
  unfold sample_{case}
  rw [model_{fn} {valid}]
  decide_closed_kernel
#print axioms refused_{case}
""")
        reports.append(f"refused_{case}")
    pieces.append("end CollectionCheck\n")
    return "\n".join(pieces), [f"'CollectionCheck.{item}' {certify_direct.AXIOMS}" for item in reports]


def check(root, bundle, out, emitter, rust_env, fixture, run, kernel, *, preflight):
    return certify_direct.check(root, bundle, out, emitter, rust_env, fixture, run, kernel,
                                preflight=preflight, prefix="Collection", folder="collection_text",
                                edits=edits, certificate=certificate, link_model=link_model)
