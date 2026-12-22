"""Independent post-validation edits to extracted LLBC, never to compiler inputs."""
from copy import deepcopy

from project import methods, project
from validate_async_llbc import CRATE, declaration, path, values


def changes(original, companion, plan):
    """Each mutant must get stuck or produce a different checked observation."""
    cases = {
        "wrongSlot": 1, "sharedPin": 1, "copyOwner": 1,
        "noMark": 2, "wrongWake": 1, "earlyComplete": 1,
        "noDropReturn": 1, "liveLoan": 1, "wrongAnswer": 2,
    }
    for name, polls in cases.items():
        doc, other = deepcopy((original, companion))
        source, _, _, _, parent, glue = methods(doc, other, plan)
        body = parent["body"]["Structured"]["body"]
        calls = {path(declaration(source, "Fun", c["call"]["func"]["Regular"]["kind"]["Fun"])): c["call"]
                 for c in values(body, "Call")}
        child = declaration(source, "Fun", calls[(CRATE, "<impl>", "poll")]["func"]["Regular"]["kind"]["Fun"])
        store, = [(p, r) for p, r in values(body, "Assign") if "Projection" in p["kind"]]
        if name == "wrongSlot":
            store[0]["kind"]["Projection"][1]["Field"][1] = 1
        elif name == "sharedPin":
            loan, = (v for v in values(body, "Ref") if isinstance(v, dict) and v.get("kind") == "Mut")
            loan["kind"] = "Shared"
        elif name == "copyOwner":
            use = store[1]["Use"][0]
            use["Copy"] = [use.pop("Move"), None]
        elif name == "noMark":
            mark, = [v for v in values(child["body"], "Const") if v["Untagged"]["kind"] == {"Bool": True}]
            mark["Untagged"]["kind"]["Bool"] = False
        elif name == "wrongWake":
            refs = [r for r in values(child["body"], "Ref") if isinstance(r, dict) and "place" in r]
            context, waker = [r for r in refs if r["kind"] == "Shared" and "Projection" in r["place"]["kind"]]
            waker["place"] = context["place"]  # pass a context instead of its waker
        elif name == "earlyComplete":
            tag, = [pair for pair in values(body, "SetDiscriminant") if pair[1] == 3]
            tag[1] = 1
        elif name == "noDropReturn":
            branch, = values(glue["body"], "Switch")
            dst, = [i for literal, i in branch["data"]["branches"]
                    if literal["Untagged"]["kind"]["Integer"]["Unsigned"] == ["U32", "3"]]
            last = branch["branches"][dst]["statements"].pop()
            if last["kind"] != "Return":
                raise ValueError("destructor arm no longer ends with a return")
        elif name == "liveLoan":
            # The caller's context argument must have died by child return.
            pending, = (s for s in values(child["body"], "Switch"))
            arm = pending["branches"][pending["data"]["branches"][0][1]]
            dead, = [s for s in arm["statements"] if s["kind"] == {"StorageDead": 2}]
            arm["statements"].remove(dead)
        elif name == "wrongAnswer":
            add = calls[("core", "num", "<impl>", "wrapping_add")]
            add["args"][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"][1] = "2"
        yield name, polls, doc, other


def controls(original, companion, plan):
    for name, polls, doc, other in changes(original, companion, plan):
        candidate = project(doc, other, plan)
        yield f"""
namespace {name}
{candidate}
example : trace program {polls} ≠ trace Input.program {polls} := by decide +kernel
end {name}
"""
