"""Compare normal poll paths in two already checked, freshly extracted LLBC files.

Only for --check-upstream, after validate_async_llbc's full canonical replay.
The Lean theorem still begins with the synchronous model.
It assumes fresh one-shot receivers, standard Ready/Pending/Pin behavior and
nonthrowing host callbacks. Task-context conversions transport an opaque token.
The optional companion check follows normal destructor branches. No pointer
interpretation or panic cleanup is performed.
"""
from copy import deepcopy
from dataclasses import dataclass

from toolchain_preflight import local_pins
from validate_async_llbc import (CRATE, HOST, RECEIVERS, REVISIONS, U32, WRAPPING,
                                 declaration, declarations, path, require, signature)
from verify_async_proof import exports as model_exports


@dataclass
class Slot:
    """Local or projected storage. A borrow carries this slot by identity."""
    value: object = None

    def load(self):
        require(self.value is not None, "read of absent or moved slot")
        return self.value

    def move(self):
        result = self.load()
        self.value = None
        return result


@dataclass
class Aggregate:
    tag: int | None
    fields: dict

    def __init__(self, tag, *args):
        # Different suspended variants store different locals at the same index.
        require(tag is None or type(tag) is int, "invalid aggregate tag")
        self.fields = {(tag, i): Slot(x) for i, x in enumerate(args)}
        self.tag = tag

    def field(self, variant, index):
        return self.fields.setdefault((variant, index), Slot())


def symbol(item):
    link = item["item_meta"]["name"]
    if not isinstance(link, list):
        return path(item)  # upstream linked representation
    parts = []
    for step in link:  # pinned model
        if "Impl" in step:
            parts.append("<impl>")
        else:
            name, index = step["Ident"]
            require(index == 0, "ambiguous model symbol")
            parts.append(name)
    return tuple(parts)


def scalar(x):
    k = x["Untagged"]["kind"]
    if "Discriminant" in k:
        return k["Discriminant"][1]
    if "Bool" in k:
        require(type(k["Bool"]) is bool, "invalid boolean")
        return k["Bool"]
    width, n = k["Integer"]["Unsigned"]
    require(width == "U32" and 0 <= int(n) < 2**32, "invalid u32")
    return int(n)


class Poll:
    """One poll gets a fresh context. A signal targets just one receiver."""
    def __init__(self, signal):
        self.context = Slot(object())
        self.waker = Slot(object())
        self.signal = signal
        self.effects = []

    def call(self, table, method, name, args):
        if name == ("core", "future", "into_future", "<impl>", "into_future"):
            return args[0]
        if name == ("core", "pin", "<impl>", "new_unchecked"):
            return Aggregate(None, args[0])
        if name[:-1] == ("core", "pin", "<impl>") and name[-1] in ("deref", "deref_mut"):
            return args[0].load().field(None, 0).load()
        if name == ("core", "task", "wake", "<impl>", "waker"):
            require(len(args) == 1 and args[0] is self.context, "wrong task context")
            return self.waker
        if name == ("core", "task", "wake", "<impl>", "wake_by_ref"):
            require(len(args) == 1 and args[0] is self.waker, "wrong waker")
            self.effects.append("wake")
            return ()
        if name == ("core", "future", "ready", "ready"):
            return ("ready", *args)
        if name == ("core", "future", "pending", "pending"):
            return ("pending",)
        require(name[-1] == "poll" and args[1] is self.context, "wrong child poll")
        if name == (CRATE, "<impl>", "poll"):
            return execute(table, method, args, self)  # execute the actual local child
        child = args[0].field(None, 0).load().load()
        if name == (HOST, "<impl>", "poll"):
            tag, index = child
            require(tag == "receiver", "wrong receiver")
            if self.signal == index:
                self.effects.append(("take", index))
                return Aggregate(0, ("word", index))
            self.effects.append(("register", index))
            return Aggregate(1)
        if name == ("core", "future", "ready", "<impl>", "poll") and child[0] == "ready":
            return Aggregate(0, child[1])
        if name == ("core", "future", "pending", "<impl>", "poll") and child == ("pending",):
            return Aggregate(1)
        raise ValueError("unknown child poll")


def execute(table, function, args, poll=None, *, dropped=None):
    """Closed fragment. Control is concrete, u32 payloads stay symbolic."""
    body = function["body"]["Structured"]
    require(len(args) == body["locals"]["arg_count"], "wrong call arity")
    slots = {i: Slot(v) for i, v in enumerate(args, 1)}

    def place(p, writing=False):
        k = p["kind"]
        require(isinstance(k, dict) and len(k) == 1, "malformed place")
        if "Local" in k:
            return slots.setdefault(k["Local"], Slot())
        base, projection = k["Projection"]
        slot = place(base, writing)
        if projection == "Deref":
            require(isinstance(slot.load(), Slot), "invalid dereference")
            return slot.load()
        # A frame writes nested fields before setting its discriminant.
        if writing and slot.value is None:
            slot.value = Aggregate(None)
        return slot.load().field(*projection["Field"])

    def operand(x):
        require(isinstance(x, dict) and len(x) == 1, "malformed operand")
        if "Const" in x:
            return scalar(x["Const"])
        if "Read" in x:
            return place(x["Read"]).load()
        if "Copy" in x:
            return place(x["Copy"][0]).load()
        return place(x["Move"]).move()

    def rhs(x):
        require(isinstance(x, dict) and len(x) == 1, "malformed assignment")
        if "Use" in x:
            return operand(x["Use"][0])
        if "BinaryOp" in x:
            op, left, right = x["BinaryOp"]
            a, b = operand(left), operand(right)
            require(type(a) is type(b) is int, "symbolic branch")
            return {"Lt": a < b, "Eq": a == b}[op]
        if "Discriminant" in x and dropped is not None:
            return place(x["Discriminant"]).load().tag
        if "Aggregate" in x:
            kind, fields = x["Aggregate"]
            return Aggregate(kind["Adt"][1], *map(operand, fields))
        require(poll is not None, "unexpected model operation")
        if "Ref" in x:
            return place(x["Ref"]["place"])
        cast, arg = x["UnaryOp"]
        require("Transmute" in cast["Cast"] and operand(arg) is poll.context,
                "wrong task-context token")
        return poll.context

    def call(info):
        target = declaration(table, "Fun", info["func"]["Regular"]["kind"]["Fun"])
        name = symbol(target)
        args = list(map(operand, info["args"]))
        if name[:-1] == ("core", "num", "<impl>") and name[-1] in WRAPPING:
            require(target["src"] == {"InherentImpl": {"self_ty": U32}}
                    and target["signature"] == signature([U32, U32], U32) and len(args) == 2,
                    "expected u32 wrapping operation")
            # Preserve order even for commutative operations, including two replies.
            return (name[-1], *args)
        require(poll is not None, "unexpected model call")
        return poll.call(table, target, name, args)

    def block(b):
        for statement in b["statements"]:
            k = statement["kind"]
            if k == "Return":
                return True
            require(isinstance(k, dict) and len(k) == 1, "unsupported statement on live path")
            if "StorageLive" in k:
                slots[k["StorageLive"]] = Slot()
            elif "StorageDead" in k:
                slots.pop(k["StorageDead"], None)
            elif "Assign" in k:
                dest, value = k["Assign"]
                place(dest, writing=True).value = rhs(value)
            elif "Call" in k:
                action = k["Call"]
                place(action["dest"]).value = call(action["call"])
            elif "Drop" in k:
                tag, index = place(k["Drop"]["place"]).move()
                require(tag == "receiver", "unexpected drop")
                if dropped is not None:
                    dropped.append(index)
                else:
                    require(poll is not None, "unexpected model drop")
                    poll.effects.append(("drop", index))
            elif "SetDiscriminant" in k:
                dest, tag = k["SetDiscriminant"]
                require(poll is not None and type(tag) is int, "invalid discriminant")
                place(dest).load().tag = tag
            elif "Switch" in k:
                switch = k["Switch"]
                data = switch["data"]
                key = data["scrutinee"]
                x = operand(key["Value"]) if "Value" in key else place(key["Discriminant"]).load().tag
                targets = {scalar(lit): i for lit, i in data["branches"]}
                require(len(targets) == len(data["branches"]) and type(x) in (bool, int)
                        and all(type(v) is type(x) for v in targets),
                        "ambiguous or symbolic switch")
                dst = targets.get(x, data["fallback"])
                require(type(dst) is int and 0 <= dst < len(switch["branches"]), "bad switch target")
                if block(switch["branches"][dst]):
                    return True
            else:
                raise ValueError("unsupported statement on a live poll path")
        return False

    require(block(body["body"]), "missing return")
    return slots[0].load()


def roots(table):
    found = {}
    for item in table["fun_decls"]:
        if item and item["item_meta"]["is_local"] and item["src"] == "Normal":
            crate, name = symbol(item)
            require(crate == CRATE and name not in found, "ambiguous async root")
            found[name] = item
    return found


def compare_task(source, constructor, task, lowered, exports, observe=None):
    name = task["name"]
    receiver = task["kind"] in RECEIVERS
    arity = len(constructor["signature"]["inputs"])
    words = [("word", i) for i in range(arity)]
    args = [("receiver", i) for i in range(arity)] if receiver else words
    frame = execute(source, constructor, args)
    require(frame.tag == 0, "wrong initial state")
    frame_id = constructor["signature"]["output"]["Untagged"]["Adt"]["id"]
    info = declaration(source, "Type", frame_id)["src"]["Coroutine"]["info"]
    resume = declaration(source, "Fun", info["resume"]["id"])

    def model(suffix, event=0):
        result = execute(lowered, exports[name + "_" + suffix], [phase, event])
        require(type(result) is (int if suffix == "step" else bool), "invalid protocol result")
        return result

    # Only pending states can be polled again. No completion, panic or
    # cancelled frame is entered. Each waiting channel gets one re-poll.
    phase, signal, consumed = 0, None, 0
    visited = set()
    while phase not in visited:
        visited.add(phase)
        previous = deepcopy(frame)
        if observe is not None:
            observe(name, phase, deepcopy(frame))
        poll = Poll(signal)
        pin = Aggregate(None, Slot(frame))
        result = execute(source, resume, [pin, poll.context], poll)
        require(result.tag in (0, 1), "unexpected Poll variant")
        pending = result.tag == 1
        wake = model("wake")
        if receiver:
            events = []
            if signal is not None:
                events += [("take", signal), ("drop", signal)]
                consumed += 1
            if pending:
                events.append(("register", consumed))
            require(wake is False and poll.effects == events and pending == (consumed < arity),
                    "receiver order or lifetime differs")
            require(model("register") is pending, "registration differs")
        else:
            require(poll.effects == (["wake"] if wake else []), "wake differs")
        if not pending:
            require(frame.tag == 1 and model("step") == 2, "completion differs")
            value = execute(lowered, exports[name], words)
            require(result == Aggregate(0, value), "continuation differs")
            if observe is not None:
                observe(name, 2, deepcopy(frame))
            return len(visited)
        # Upstream Suspend0 and Suspend1 map to waiting phases 1 and 5.
        waiting = {3: 1, 4: 5}.get(frame.tag)
        require(not result.fields and waiting is not None and model("step") == waiting, "suspension differs")
        signal = None
        if phase != waiting:
            phase = waiting
            continue
        # A re-poll reaches a fixed point. For a channel, consume one delivery
        # before the next poll. An ordinary pending() has no other live path.
        require(frame == previous, "pending re-poll changed the frame")
        if not receiver:
            require(task["kind"] == "never", "unexpected permanent wait")
            return len(visited)
        signal = consumed
        # The trusted host consumes the registration and wakes on signal.
        # Its payload becomes available to the next call of Receiver::poll.
        event, after = [(1, 4), (3, 6)][signal]
        require(model("step", event) == after and model("wake", event) is True
                and model("register", event) is False, "delivery differs")
        phase = after
    raise ValueError("unexpected cycle of poll states")


def check_bridge(original, model, plan, *, observe=None):
    """Require both extraction versions. Reject all unrecognized live paths."""
    try:
        for doc, versions in [(original, REVISIONS), (model, (local_pins()["charon_version"],))]:
            table = doc["translated"]
            require(doc["has_errors"] is False and doc["charon_version"] in versions
                    and table["crate_name"] == CRATE and table["preset"] == "Aeneas"
                    and table["runtime_checks"]["overflow_checks"] is True,
                    "wrong async extraction version or partial data")
        source, lowered = declarations(original), declarations(model)
        before, after = roots(source), roots(lowered)
        require(set(after) == model_exports(plan), "wrong model inventory")
        expected = set(plan["synchronous"]) | {t["name"] for t in plan["tasks"]}
        require(set(before) == expected, "wrong source inventory")
        for name in plan["synchronous"]:
            inputs = [("word", 0)]
            require(execute(source, before[name], inputs) == execute(lowered, after[name], inputs),
                    "synchronous control differs")
        rows = 0
        for task in plan["tasks"]:
            try:
                rows += compare_task(source, before[task["name"]], task, lowered, after, observe)
            except ValueError as error:
                raise ValueError(f"{task['name']}: {error}") from error
        require(rows > 0, "empty async bridge")
        return rows
    except (AttributeError, KeyError, TypeError, IndexError, RecursionError, ValueError) as exc:
        raise ValueError(f"async poll comparison failed: {exc}") from exc
