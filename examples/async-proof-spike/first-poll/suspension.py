"""Render the complete normal control tree. Lean chooses every live branch."""
import json
from pathlib import Path

DRIVER = "subject::drive"
PIN_DROP = "core::pin::PinMacroHelper::{impl Destruct for PinMacroHelper<T>}::drop_glue"
FRAME_DROP = "subject::original::with_pending::{async}::{impl Destruct for {async}}::drop_glue"


def program(pretty):
    def function(name):
        _, rest = pretty.split("// Full name: " + name + "\n")
        _, content = rest.split("\n{\n", 1)
        _, code = content.split("\n}\n", 1)[0].split("\n\n", 1)
        return block(code.splitlines(), 4)

    def block(lines, indent):
        pad = " " * indent
        ops, i = [], 0
        while i < len(lines):
            line = lines[i].strip()
            if not line or lines[i] != pad + line:
                raise ValueError(f"unexpected statement nesting: {line}")
            i += 1
            label = json.dumps(line)
            if line.startswith(("storage_live(", "storage_dead(")):
                continue
            if line.startswith("↳⚡"):
                while i < len(lines) and lines[i].startswith(pad + " "):
                    i += 1
                continue
            if line.startswith("drop["):
                target = PIN_DROP if "PinMacroHelper::" in line else FRAME_DROP
                ops.append(f"Control.drop {label} {function(target)}")
            elif line.startswith("if "):
                mid = lines.index(pad + "} else {", i)
                end = lines.index(pad + "}", mid + 1)
                yes = block(lines[i:mid], indent + 4)
                no = block(lines[mid + 1:end], indent + 4)
                ops.append(f"branch {label} {yes} {no}")
                i = end + 1
            elif line in ("match (*_9) {", "switch move _2 {"):
                arms = []
                while lines[i] != pad + "}":
                    arm = lines[i].strip()
                    if not arm.endswith(" => {") or lines[i] != pad + "    " + arm:
                        raise ValueError(f"unexpected switch arm: {arm}")
                    end = lines.index(pad + "    },", i + 1)
                    body = block(lines[i + 1:end], indent + 8)
                    arms.append(f"({json.dumps(arm)}, {body})")
                    i = end + 1
                ops.append(f"dispatch {label} [" + ",\n".join(arms) + "]")
                i += 1
            elif line == "loop {":
                # The resumed-after-return and resumed-after-panic loops must
                # be unreachable. Selecting either makes replay fail.
                ops.append("blocked")
                i = lines.index(pad + "}", i) + 1
            else:
                ops.append(f"line {label}")
        return "[" + ",\n".join(ops) + "]"

    return function(DRIVER)


def generate(raw, derived, dest):
    text = (Path(__file__).parent / "pending/Control.lean").read_text()
    text += "\nnamespace FirstPoll\nopen Control Aeneas Aeneas.Std Verification\n"
    for label, view, source in (("original", "false", raw), ("derived", "true", derived)):
        text += f"""
noncomputable def {label}Body (line : String → Action) : List Action := {program(source)}

noncomputable def {label}Program : List Action := {label}Body Control.line

noncomputable def {label} (stop : Stop) : CheckedPath stop where
  ops := body {view} stop
  source := {label}Program
  faithful := by
    intro start resume h
    subst stop
    cases start <;> cases resume <;> rfl
"""
    text += """
theorem reject_edits (fault : Fault) (resume : Bool) :
    replay (originalBody (edited fault)) true resume = none ∧
    replay (derivedBody (edited fault)) true resume = none := by
  cases fault <;> exact ⟨rfl, rfl⟩

theorem reduce_poll (x : U32) (start resume : Bool) :
    let stop := choose start resume
    let result := some (Stage.done stop.tag x (expected x start resume))
    replay originalProgram start resume = some (visible stop, (original stop).ops.flatMap Block.lines) ∧
    replay derivedProgram start resume = some (visible stop, (derived stop).ops.flatMap Block.lines) ∧
    FirstPoll.run x start resume (original stop).ops = result ∧
    FirstPoll.run x start resume (derived stop).ops = result ∧
    observe.observe x start resume = .ok (expected x start resume) := by
  let stop := choose start resume
  refine ⟨(original stop).faithful start resume rfl, (derived stop).faithful start resume rfl, ?_⟩
  cases start <;> cases resume <;> exact ⟨rfl, rfl, observer_correct _ _ _⟩

#print axioms original
#print axioms derived
#print axioms reduce_poll
end FirstPoll
"""
    dest.write_text(text)
