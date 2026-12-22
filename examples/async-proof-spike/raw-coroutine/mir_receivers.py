"""Compare the receiver parent with its external contract and pinned scalar model."""

from check_async_bridge import execute, roots
from project import nat
from validate_async_llbc import declarations, require


def contract(pair, phase, event):
    """Return (phase, wake, register). An unmatched signal is inert."""
    if phase in (2, 3):
        return phase, False, False
    if event == 2:
        return 3, False, False
    if event == 0:
        if phase in (0, 1):
            return 1, False, True
        if pair and phase in (4, 5):
            return 5, False, True
        return 2, False, False
    if phase == 1 and event == 1:
        return 4, True, False
    if pair and phase == 5 and event == 3:
        return 6, True, False
    return phase, False, False


def check_model(task, model, pair):
    table = declarations(model)
    functions = roots(table)
    name = task["name"]
    for phase in range(7 if pair else 5):
        for event in range(4):
            expected = contract(pair, phase, event)
            for suffix, value in zip(("step", "wake", "register"), expected, strict=True):
                actual = execute(table, functions[f"{name}_{suffix}"], [phase, event])
                require(type(actual) is type(value) and actual == value,
                        f"wrong {suffix} for phase {phase}, event {event}")
    args = [("word", 0)]
    answer, term = args[0], "x"
    if pair:
        args.append(("word", 1))
        answer = ("wrapping_add", *args)
    else:
        for op in task["ops"]:
            answer = ("wrapping_add", answer, op["operand"])
            term = f"(.add {term} (.lit {nat(op['operand'])}))"
    require(execute(table, functions[name], args) == answer, "receiver continuation differs")
    return term


def receiver_claim(index, task, model, output, program):
    pair = task["kind"] == "sequence"
    term = check_model(task, model, pair)
    if pair:
        claim = "TwoReceivers program"
        proof = "⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ⟨?_, ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩⟩"
    else:
        claim = f"Began program [0] ∧ ∀ x, Completes program (firstWait program [0]) 0 3 x {term}"
        proof = "⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩"
    # Check the first suspension can still be reached after the edit.
    # Releasing it must now fail because one receiver is left live.
    if pair:
        marker, replacement, ids = "pure (.bit true)", "pure (.bit false)", "[0, 1]"
    else:
        marker, replacement, ids = "dropAt (1, [.deref, .field (some 3) 0])\n", "", "[0]"
    require(output.count(marker) == 1, "missing receiver cleanup control")
    return f"""
namespace Case{index}
namespace Changed
{program(output.replace(marker, replacement))}
example : (firstWait program {ids}).isSome = true ∧
    (runFrom (firstWait program {ids}) (release program) []).isNone = true := by decide +kernel
end Changed
{program(output)}
theorem agrees : {claim} := by
  refine {proof} <;> rfl'
#print axioms agrees
end Case{index}
"""
