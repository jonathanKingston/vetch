"""Select the three reviewed start/resume paths, including nested drop glue."""
import json

DRIVER = "subject::drive"
PIN_DROP = "core::pin::PinMacroHelper::{impl Destruct for PinMacroHelper<T>}::drop_glue"
FRAME_DROP = "subject::original::with_pending::{async}::{impl Destruct for {async}}::drop_glue"
STOPS = (("before", 0), ("once", 3), ("twice", 1))


def instructions(pretty, tag):
    decisions = {"if copy start {": tag != 0, "if copy resume {": tag == 1,
                 "if move _17 {": False, "if move _28 {": True}
    variants = iter(("{async}::Unresumed", "{async}::Suspend0"))
    drop_arm = {0: "0u32", 3: "3u32", 1: "_"}[tag]

    def function(name):
        _, rest = pretty.split("// Full name: " + name + "\n")
        _, content = rest.split("\n{\n", 1)
        _, code = content.split("\n}\n", 1)[0].split("\n\n", 1)
        return (yield from block(code.splitlines(), 4))

    def block(lines, indent):
        pad = " " * indent
        i = 0
        while i < len(lines):
            line = lines[i].strip()
            if not line or lines[i] != pad + line:
                raise ValueError(f"unexpected statement nesting: {line}")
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
            if line.startswith("drop["):
                target = PIN_DROP if "PinMacroHelper::" in line else FRAME_DROP
                yield from function(target)
                continue
            if line.startswith("if "):
                mid = lines.index(pad + "} else {", i)
                end = lines.index(pad + "}", mid + 1)
                if decisions[line]:
                    arm = lines[i:mid]
                else:
                    yield "} else {"
                    arm = lines[mid + 1:end]
                if (yield from block(arm, indent + 4)):
                    return True
                i = end + 1
            elif line in ("match (*_9) {", "switch move _2 {"):
                label = (drop_arm if line.startswith("switch") else next(variants)) + " => {"
                end = lines.index(pad + "}", i)
                start = lines.index(pad + "    " + label, i, end)
                stop = lines.index(pad + "    },", start, end)
                yield label
                if (yield from block(lines[start + 1:stop], indent + 8)):
                    return True
                i = end + 1
        return False

    return list(function(DRIVER))


def generate(raw, derived, dest):
    text = "import Suspend\nnamespace FirstPoll\nopen Aeneas Aeneas.Std Verification\n"
    for label, view, source in (("original", "false", raw), ("derived", "true", derived)):
        text += f"def {label} : Stop → Projection\n"
        for stop, tag in STOPS:
            lines = json.dumps(instructions(source, tag), indent=2)
            text += f"  | .{stop} => ⟨body {view} .{stop}, {lines}, by rfl⟩\n"
    text += """
theorem reduce_poll (x : U32) (start resume : Bool) :
    let stop := choose start resume
    let result := some (Stage.done stop.tag x (expected x start resume))
    run x start resume (original stop).ops = result ∧
    run x start resume (derived stop).ops = result ∧
    observe.observe x start resume = .ok (expected x start resume) := by
  cases start <;> cases resume <;> exact ⟨rfl, rfl, observer_correct _ _ _⟩

#print axioms original
#print axioms derived
#print axioms reduce_poll
end FirstPoll
"""
    dest.write_text(text)
