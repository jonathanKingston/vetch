"""Normal-only LLBC → Lean projection after canonical validation and destructor linking.

This serializer emits register operations, never precomputed effects or branch outcomes.
Only checked natural numbers and fixed tokens may enter the generated Lean.
"""
from dataclasses import dataclass

from check_async_bridge import roots, scalar
from check_async_drops import linked_methods
from validate_async_llbc import CRATE, HOST, declaration, declarations, path, require


def nat(n):
    require(type(n) is int and 0 <= n < 2**32, "invalid index")
    return str(n)


def optional(n):
    return "none" if n is None else "(some " + nat(n) + ")"


def items(seq):
    return "[" + ", ".join(seq) + "]"


def place(p):
    projections = []
    while "Projection" in p["kind"]:
        p, proj = p["kind"]["Projection"]
        if proj == "Deref":
            projections.append(".deref")
        else:
            variant, index = proj["Field"]
            projections.append(f".field {optional(variant)} {nat(index)}")
    return "(" + nat(p["kind"]["Local"]) + ", " + items(reversed(projections)) + ")"


def operand(op):
    require(len(op) == 1, "ambiguous operand")
    if "Const" in op:
        value = scalar(op["Const"])
        if type(value) is bool:
            return "pure (.bit " + ("true" if value else "false") + ")"
        return "pure (.word (.lit " + nat(value) + "))"
    if "Move" in op:
        return "move " + place(op["Move"])
    if "Read" in op:
        return "readPin " + place(op["Read"])
    return "copy " + place(op["Copy"][0])


def apply(op, args):
    return "eval " + op + " " + items(map(operand, args))


def rhs(table, name, expr):
    require(len(expr) == 1, "ambiguous rvalue")
    if "Use" in expr:
        return operand(expr["Use"][0])
    if "Ref" in expr:
        r = expr["Ref"]
        mode = {"TwoPhaseMut": ".twoPhase", "Mut": ".mut", "Shared": ".shared"}[r["kind"]]
        return f"ref {mode} " + place(r["place"])
    if "UnaryOp" in expr:
        kind, arg = expr["UnaryOp"]
        require("Transmute" in kind["Cast"], "unknown cast")
        return apply(".transmute", [arg])
    if "Discriminant" in expr:
        return "tagOf " + place(expr["Discriminant"])
    kind, args = expr["Aggregate"]
    ty, tag, field = kind["Adt"]
    require(field is None, "union aggregate")
    if ty["builtin"] == "Tuple":
        require(tag is None and not args, "expected ()")
        return apply(".unit", [])
    key = path(declaration(table, "Type", ty["id"]))
    if key == (CRATE, name, "<builtin>"):
        return apply("(.frame " + nat(tag) + ")", args)
    if key == ("core", "task", "poll", "Poll"):
        return apply("(.reply " + nat(tag) + ")", args)
    require(tag is None, "unexpected variant")
    op = {("core", "future", "ResumeTy"): ".resume", (CRATE, "PendingOnce"): ".child",
          (CRATE, "WakeOnce"): ".child"}[key]
    return apply(op, args)


CALLS = {
    (HOST, "<impl>", "poll"): ".pollReceiver",
    ("core", "future", "into_future", "<impl>", "into_future"): ".intoFuture",
    ("core", "future", "ready", "ready"): ".ready",
    ("core", "future", "ready", "<impl>", "poll"): ".pollReady",
    ("core", "pin", "<impl>", "new_unchecked"): ".newUnchecked",
    ("core", "pin", "<impl>", "deref"): ".deref",
    ("core", "pin", "<impl>", "deref_mut"): ".derefMut",
    ("core", "task", "wake", "<impl>", "waker"): ".waker",
    ("core", "task", "wake", "<impl>", "wake_by_ref"): ".wakeByRef",
    ("core", "num", "<impl>", "wrapping_add"): ".wrappingAdd",
}


def methods(original, companion, description):
    task, = description["tasks"]
    require(task["kind"] in ("pending_once", "wake_once", "ready", "controlled", "sequence"), "unknown task")
    name = task["name"]
    source, witness = declarations(original), declarations(companion)
    ctor = roots(source)[name]
    frame = declaration(source, "Type", ctor["signature"]["output"]["Untagged"]["Adt"]["id"])
    resume = declaration(source, "Fun", frame["src"]["Coroutine"]["info"]["resume"]["id"])
    glue, _ = linked_methods(original, companion, description)[name]
    return source, witness, name, ctor, resume, glue


@dataclass(frozen=True)
class Branch:
    expr: str
    labels: tuple
    fallback: int | None
    arms: tuple


def projected_bodies(original, companion, description):
    """One representation for the Lean serializer and the optional MIR comparison."""
    source, witness, name, ctor, resume, glue = methods(original, companion, description)
    child = []

    def statement(table, k):
        if k == "Return":
            return "finish"
        require(isinstance(k, dict) and len(k) == 1, "unknown statement")
        if "Loop" in k:
            return "failure"  # panic loops are outside our domain, never silently skipped
        if "StorageLive" in k:
            return "live " + nat(k["StorageLive"])
        if "StorageDead" in k:
            return "dead " + nat(k["StorageDead"])
        if "Assign" in k:
            dest, x = k["Assign"]
            return f"assign {place(dest)} ({rhs(table, name, x)})"
        if "SetDiscriminant" in k:
            dest, tag = k["SetDiscriminant"]
            return f"setTag {place(dest)} {nat(tag)}"
        if "Drop" in k:
            drop = k["Drop"]
            target = declaration(table, "Fun", drop["fn_ptr"]["kind"]["Fun"])
            require(drop["kind"] == "Precise" and target["body"] == "Opaque"
                    and path(target) == (HOST, "Receiver", "<impl>", "<builtin>"),
                    "unknown external drop")
            return "dropAt " + place(drop["place"])
        if "Call" in k:
            call = k["Call"]["call"]
            method = declaration(table, "Fun", call["func"]["Regular"]["kind"]["Fun"])
            key = path(method)
            if key == (CRATE, "<impl>", "poll"):
                require(not child and table is source, "multiple children")
                child.append(method)
                op = "(.poll childPoll)"
            else:
                op = CALLS[key]
            return "assign " + place(k["Call"]["dest"]) + " (" + apply(op, call["args"]) + ")"
        switch = k["Switch"]
        data = switch["data"]
        scrut = data["scrutinee"]
        expr = operand(scrut["Value"]) if "Value" in scrut else rhs(table, name, scrut)
        targets = [(scalar(literal), index) for literal, index in data["branches"]]
        require(len(dict(targets)) == len(targets), "duplicate cases")
        labels = tuple((int(label), index) for label, index in targets)
        return Branch(expr, labels, data["fallback"], tuple(block(table, b) for b in switch["branches"]))

    def block(table, b):
        return tuple(statement(table, s["kind"]) for s in b["statements"])

    def function(table, item, arity):
        body = item["body"]["Structured"]
        require(body["locals"]["arg_count"] == arity, "wrong call arity")
        return block(table, body["body"])

    arity = 2 if description["tasks"][0]["kind"] == "sequence" else 1
    bodies = {"ctor": function(source, ctor, arity), "resume": function(source, resume, 2),
              "drop": function(witness, glue, 1)}
    if child:
        bodies["child"] = function(source, child[0], 2)
    return bodies


def render(bodies):
    def statement(s):
        if isinstance(s, str):
            return s
        pairs = items(f"({nat(label)}, {nat(index)})" for label, index in s.labels)
        return f"branch ({s.expr}) {pairs} {optional(s.fallback)} {items(map(block, s.arms))}"

    def block(b):
        return "block [" + ",\n    ".join(map(statement, b)) + "]"

    prefix = "def childPoll : Code :=\n  " + block(bodies["child"]) + "\n" if "child" in bodies else ""
    main = ",\n    ".join(block(bodies[k]) for k in ("ctor", "resume", "drop"))
    return prefix + f"def program : Program :=\n  ⟨{main}⟩\n"


def project(original, companion, description):
    return render(projected_bodies(original, companion, description))
