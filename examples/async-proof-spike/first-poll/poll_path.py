"""Project the sole fresh success path from the reviewed Charon pretty-print."""
import json


def path(lines, indent):
    """Retain actual statement text and both branch decisions, in program order."""
    i = 0
    pad = " " * indent
    while i < len(lines):
        line = lines[i].strip()
        if not line or lines[i] != pad + line:
            raise ValueError(f"unexpected nesting in driver: {line}")
        i += 1
        if line.startswith(("storage_live(", "storage_dead(")):
            continue
        if line.startswith("↳⚡"):
            while i < len(lines) and lines[i].startswith(pad + " "):
                i += 1
            continue
        yield line
        if line == "return":
            return True
        if line.startswith("match "):
            arm = {"match (*_4) {": "{async}::Unresumed => {", "match _11 {": "Option::Some => {"}[line]
            end = lines.index(pad + "}", i)
            start = lines.index(pad + "    " + arm, i, end)
            stop = lines.index(pad + "    },", start, end)
            yield arm
            if (yield from path(lines[start + 1:stop], indent + 8)):
                return True
            i = end + 1
    return False


def trace(pretty):
    header = "// Full name: subject::drive\npub fn drive(x: u32) -> Poll<u32>\n{\n"
    _, rest = pretty.split(header)
    body, _ = rest.split("\n}\n", 1)
    _, code = body.split("\n\n", 1)
    return list(path(code.splitlines(), 4))


def generate(case, raw, original, derived, folder):
    types = json.loads(raw)["translated"]["type_decls"]

    def layout(index):
        decl = types[index]
        return decl.get("Ok", decl)["layout"][0]["value"]

    ready = case == "ready"
    if ready and not all(layout(index)["repr"]["transparent"] is True for index in (10, 11)):
        raise ValueError("expected transparent Pin and PinHelper")
    variants = layout(8)["variant_layouts"]
    (offset, tag), = variants[1]["tagger"]
    fields = [[field["chosen"] for field in item["field_offsets"]] for item in variants]
    if (tag != {"Unsigned": ["U8", "1"]} or offset != (12 if ready else 4)
            or fields != [[0], [0], [0]] + ([[0, 4]] if ready else [])):
        raise ValueError("unexpected captured word, child field or returned tag")

    # The selected instructions remain data. Lean must reproduce every string
    # from the reviewed operations before reducing their semantics.
    body = "import Frame\nimport Observed\nnamespace FirstPoll\nopen Aeneas Aeneas.Std Verification\n"
    child = "true" if ready else "false"
    for label, rewrite, text in (("original", "false", original), ("derived", "true", derived)):
        statements = json.dumps(trace(text), indent=2)
        body += f"def {label} : Projection := ⟨body {child} {rewrite}, {statements}, by rfl⟩\n"
    body += f"def tagOffset : Nat := {offset}\n"
    body += """
theorem reduce_poll (x : U32) :
    run x tagOffset .start original.ops = run x tagOffset .start derived.ops ∧
    run x tagOffset .start derived.ops = some (.done x (nextWord x)) ∧
    observe.observe x = .ok (.Ready (nextWord x)) := by
  exact ⟨rfl, rfl, observer_correct x⟩

#print axioms original
#print axioms derived
#print axioms reduce_poll
end FirstPoll
"""
    (folder / "Projected.lean").write_text(body)
