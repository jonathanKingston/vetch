"""Check normal coroutine destruction in the optional upstream lane.

A separate crate appends a function that owns a fresh future until scope exit.
This makes its generated Destruct method reachable. We use only that method
and the frame layout from the augmented crate. The constructor and poll states
are always taken from the original, canonically checked extraction.
"""
from check_async_bridge import Aggregate, Slot, check_bridge, execute, roots
from validate_async_llbc import (CRATE, HOST, RECEIVERS, REVISIONS, UNIT, checked_method,
                                 declaration, declarations, ident, nominal, path, require, signature, values)


def witnesses(plan):
    used = set(plan["synchronous"]) | {t["name"] for t in plan["tasks"]}
    for task in plan["tasks"]:
        name = ident(task["name"])
        helper = "dispose_" + name
        while helper in used:
            helper += "_"
        used.add(helper)
        yield task, helper


def companion_source(original, plan):
    source = original["translated"]["files"][0]["contents"]
    functions = []
    for task, helper in witnesses(plan):
        kind = task["kind"]
        width = 0 if kind == "never" else 2 if kind == "sequence" else 1
        ty = "Receiver" if kind in RECEIVERS else "u32"
        params = ", ".join(f"arg{i}: {ty}" for i in range(width))
        args = ", ".join(f"arg{i}" for i in range(width))
        functions.append(f"pub fn {helper}({params}) {{ let _future = {task['name']}({args}); }}")
    return source + "\n" + "\n".join(functions) + "\n"


def destructor(table, ctor, shim, name):
    call, = values(shim["body"], "Call")
    drop, = values(shim["body"], "Drop")
    frame = ctor["signature"]["output"]
    require(call["call"]["func"]["Regular"]["kind"] == {"Fun": ctor["def_id"]}
            and call["dest"] == drop["place"] and drop["kind"] == "Precise"
            and drop["place"]["ty"] == frame, "wrong future in drop witness")
    fn = declaration(table, "Fun", drop["fn_ptr"]["kind"]["Fun"])
    borrowed = {"Untagged": {"Ref": [{"Var": {"Free": 0}}, frame, "Mut"]}}
    require(path(fn) == (CRATE, name, "<builtin>", "<impl>", "<builtin>")
            and fn["signature"] == {**signature([borrowed], UNIT), "is_unsafe": True}
            and fn["item_meta"]["is_local"] is True and fn["item_meta"]["opacity"] == "Transparent"
            and checked_method(table, fn, ("core", "marker", "Destruct"), "Builtin") == [frame],
            "unlinked coroutine destructor")
    body = fn["body"]["Structured"]
    require(not list(values(body, "Call")) and not list(values(body, "Transmute")),
            "unexpected call in destructor")
    for action in values(body, "Drop"):
        method = declaration(table, "Fun", action["fn_ptr"]["kind"]["Fun"])
        receiver = action["place"]["ty"]
        require(action["kind"] == "Precise" and nominal(table, receiver) == (HOST, "Receiver")
                and path(method) == (HOST, "Receiver", "<impl>", "<builtin>")
                and method["body"] == "Opaque" and method["item_meta"]["is_local"] is False
                and checked_method(table, method, ("core", "marker", "Destruct"), "Builtin") == [receiver],
                "unexpected receiver destructor")
    return fn


def linked_methods(original, companion, plan):
    source, table = declarations(original), declarations(companion)
    require(companion["charon_version"] == original["charon_version"] in REVISIONS
            and companion["has_errors"] is False
            and table["files"][0]["contents"] == companion_source(original, plan)
            and table["crate_name"] == CRATE and table["preset"] == "Aeneas"
            and table["runtime_checks"]["overflow_checks"] is True, "wrong destructor extraction")
    before, after = roots(source), roots(table)
    methods = {}
    for task, helper in witnesses(plan):
        name = task["name"]
        ctor = before[name]
        frame_id = ctor["signature"]["output"]["Untagged"]["Adt"]["id"]
        frame = declaration(source, "Type", frame_id)
        other = declaration(table, "Type", frame_id)
        require(ctor["signature"] == after[name]["signature"] and frame["kind"] == other["kind"]
                and path(frame) == path(other), "coroutine layout changed")
        count = len(ctor["signature"]["inputs"]) if task["kind"] in RECEIVERS else 0
        methods[name] = destructor(table, after[name], after[helper], name), count
    return methods


def check_drops(original, model, plan, companion):
    """Cancel each reachable state on a copy. A returned frame releases nothing twice."""
    try:
        methods = linked_methods(original, companion, plan)
        lowered, table = declarations(model), declarations(companion)
        exports = roots(lowered)
        live = done = 0

        def observe(name, phase, frame):
            nonlocal live, done
            destroy, channels = methods[name]
            complete = phase == 2
            # During the second await the first receiver has already dropped.
            # A fresh or first-waiting pair still owns the unpolled second one.
            first = 1 if phase in (5, 6) else 0
            expected = [] if complete else list(range(first, channels))
            dropped = []
            unit = execute(table, destroy, [Slot(frame)], dropped=dropped)
            require(unit == Aggregate(None) and dropped == expected,
                    f"phase {phase} dropped {dropped}, expected {expected}")
            # The driver only cancels live frames. A cancel event on the
            # completed scalar machine must leave it closed without effects.
            for suffix, result in (("step", 2 if complete else 3), ("wake", False), ("register", False)):
                if suffix == "register" and not channels:
                    continue
                actual = execute(lowered, exports[name + "_" + suffix], [phase, 2])
                require(type(actual) is type(result) and actual == result, f"wrong cancel {suffix}")
            if complete:
                done += 1
            else:
                live += 1

        polls = check_bridge(original, model, plan, observe=observe)
        require(polls == live, "missing live cancellation state")
        return polls, live, done
    except (AttributeError, KeyError, TypeError, IndexError, RecursionError, ValueError) as error:
        raise ValueError(f"async destruction comparison failed: {error}") from error
