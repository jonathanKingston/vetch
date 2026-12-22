"""Source-only obligations for the two fixed fixtures with opaque external receivers."""
from copy import deepcopy

from check_async_bridge import scalar
from project import methods, project
from validate_async_llbc import declaration, path, require, values


def normal(block):
    """Normal instructions only. Leave unwind edges untouched."""
    for statement in block["statements"]:
        kind = statement["kind"]
        if kind == "Return":
            continue
        if "Switch" in kind:
            for arm in kind["Switch"]["branches"]:
                yield from normal(arm)
        yield kind


def controls(original, companion, description):
    """Alter a copy *after* canonical validation, never a compiler input."""
    cases = {
        "duplicateCapture": "opened p [0, 1]",
        "reverseFreshDrops": "runFrom (opened p [0, 1]) (release p) []",
        "clearUnpolledFlag": "runFrom (firstWait p [0, 1]) (release p) []",
        "skipFirstDrop": "secondWait p .input",
        "skipSecondDrop": "runFrom (secondWait p .input) (release p) []",
        "wrongSecondTag": "secondWait p .input",
        "reverseOperands": "runFrom (secondWait p .input) (poll p) [(1, some (.lit 8))]",
    }
    for name, observation in cases.items():
        source, witness = deepcopy((original, companion))
        table, _, _, ctor, poll, glue = methods(source, witness, description)
        body = poll["body"]["Structured"]["body"]
        switch, = (s["kind"]["Switch"] for s in glue["body"]["Structured"]["body"]["statements"]
                   if "Switch" in s["kind"] and "Move" in s["kind"]["Switch"]["data"]["scrutinee"]["Value"])
        targets = {scalar(lit): i for lit, i in switch["data"]["branches"]}
        if name == "duplicateCapture":
            aggregate, = values(ctor["body"], "Aggregate")
            aggregate[1][1] = aggregate[1][0]
        elif name == "reverseFreshDrops":
            arm = switch["branches"][targets[0]]["statements"]
            require(all("Drop" in s["kind"] for s in arm[:2]), "expected both original captures")
            arm[0], arm[1] = arm[1], arm[0]
        elif name == "clearUnpolledFlag":
            flag, = (k for k in normal(body) if "Assign" in k and
                     any(v["Untagged"]["kind"] == {"Bool": True} for v in values(k, "Const")))
            flag["Assign"][1]["Use"][0]["Const"]["Untagged"]["kind"]["Bool"] = False
        elif name == "skipFirstDrop":
            root = body["statements"]
            call, = (s for s in root if "Drop" in s["kind"]
                     and [3, 3] in values(s["kind"]["Drop"]["place"], "Field"))
            root.remove(call)
        elif name == "skipSecondDrop":
            arm = switch["branches"][targets[4]]["statements"]
            call, = (s for s in arm if "Drop" in s["kind"])
            arm.remove(call)
        elif name == "wrongSecondTag":
            for k in normal(body):
                if "SetDiscriminant" in k and k["SetDiscriminant"][1] == 4:
                    k["SetDiscriminant"][1] = 3
        elif name == "reverseOperands":
            for k in normal(body):
                if "Call" in k:
                    call = k["Call"]["call"]
                    method = declaration(table, "Fun", call["func"]["Regular"]["kind"]["Fun"])
                    if path(method)[-1] == "wrapping_add":
                        call["args"].reverse()
        yield f"""
namespace {name}
{project(source, witness, description)}
def observe (p : Program) := seen ({observation})
example : observe program ≠ observe Input.program := by decide +kernel
end {name}
"""


def receiver_proof(case, original, companion, description):
    task, = description["tasks"]
    require(task["name"] == task["kind"] == case and case in ("controlled", "sequence"),
            "unexpected receiver fixture")
    args = original, companion, description
    if case == "sequence":
        claim = "TwoReceivers"
        term = "⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ⟨?_, ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩⟩"
        edits = "".join(controls(*args))
    else:
        claim = "OneReceiver"
        term = "⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩"
        edits = ""
    return f"""import ReceiverPaths
open Raw
set_option maxHeartbeats 20000000
set_option maxRecDepth 100000

namespace Input
{project(*args)}
end Input
{edits}
namespace AsyncProtocol.ReceiverPaths
theorem verified : {claim} Input.program := by
  refine {term} <;> rfl'
#print axioms verified
end AsyncProtocol.ReceiverPaths
"""


def export_proof(case, module, description):
    """Bind the projected terminal poll to the independently checked value exports."""
    from verify_async_proof import proofs

    source, claims = proofs(module, description)
    pair = case == "sequence"
    checker = "Raw.Pair" if pair else "Raw"
    body = "import ReceiverExports\nimport Evidence\n" + source + f"""
namespace AsyncProtocol
open Aeneas Aeneas.Std
set_option Aeneas.customDoElab false
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

theorem bindings : Raw.receiverKernel program path "{case}" {2 if pair else 1} = true := by
  decide_closed_kernel
theorem arithmetic : {checker}.checked program path "{case}" := by decide_closed_kernel
"""
    if pair:
        body += """
theorem source_target (x y : U32) :
    let answer : Raw.Word := .add .input (.lit y.val)
    Raw.Completes Input.program (Raw.secondWait Input.program .input) 1 4 (.lit y.val) answer ∧
    ∃ r, CrateModel.sequence x y = .ok r ∧ r.val = answer.denote x.val ∧
      ∃ fuel h, JsCore.callExport fuel program path "sequence" [.num x.val, .num y.val] =
        .ok (.num r.val, h) := by
  refine ⟨(ReceiverPaths.verified.2 .input).2.2 (.lit y.val), _, rfl, rfl, ?_⟩
  exact Raw.Pair.value_sound arithmetic x y
"""
    else:
        body += """
theorem source_target (x : U32) :
    Raw.Completes Input.program (Raw.firstWait Input.program [0]) 0 3 .input Raw.plusOne ∧
    ∃ r, CrateModel.controlled x = .ok r ∧ r.val = Raw.plusOne.denote x.val ∧
      ∃ fuel h, JsCore.callExport fuel program path "controlled" [.num x.val] =
        .ok (.num r.val, h) := by
  refine ⟨ReceiverPaths.verified.2 .input, _, rfl, rfl, ?_⟩
  exact Raw.value_sound arithmetic x
"""
    for claim in ("exact_bytes", "bindings", "source_target"):
        body += f"#print axioms {claim}\n"
        claims.append(claim)
    return body + "end AsyncProtocol\n", claims
