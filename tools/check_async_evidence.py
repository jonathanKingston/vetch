"""Negative controls for the optional upstream async evidence lane."""

from pathlib import Path
import tempfile

import compile_async
from check_async_bridge import check_bridge, roots
from check_async_drops import check_drops, linked_methods
from validate_async_llbc import INDEXED, U32, declarations, path, read, validate, values


def verify_await_binding(bundle, source, module, env, upstream):
    """Cross-check a named await result against the original direct expression."""
    expression = {"ready": "std::future::ready(x).await", "controlled": "receiver.await"}[source.stem]
    original = source.read_text()
    if original.count(expression) != 1:
        raise AssertionError(f"Expected one await in {source}")
    with tempfile.TemporaryDirectory(prefix="async-binding-") as folder:
        bound = Path(folder) / source.name
        bound.write_text(original.replace(expression, f"let reply = {expression}; reply"))
        result = Path(folder) / module.name
        compile_async.compile_task(bundle, bound, result, env, upstream=upstream)
        for suffix in (".lowered.rs", ".llbc", ".mjs", ".d.mts"):
            if result.with_suffix(suffix).read_bytes() != module.with_suffix(suffix).read_bytes():
                raise AssertionError(f"Binding changed the shared {source.stem} output {suffix}")
        plan = read(result.with_suffix(".async.json"))
        task, = plan["tasks"]
        if task.get("await_binding") != "reply":
            raise AssertionError("Missing await binding in source plan")
        task["await_binding"] = "different"
        try:
            validate(read(result.with_suffix(".upstream.llbc")), plan, upstream / "charon", bound)
        except ValueError as error:
            if "LLBC differs from the canonical" not in str(error):
                raise
        else:
            raise AssertionError("Accepted an edited await binding")


def ready_edits(document, plan):
    table = declarations(document)
    poll_error = ("invalid async definition identity" if document["charon_version"] == INDEXED
                  else "unresolved Fun")
    local = [f for f in table["fun_decls"] if f and f["item_meta"]["is_local"]]
    poll, = [f for f in local if path(f)[-1] == "poll"]
    sync, = [f for f in local if path(f)[-1] == "sync_add"]
    implementation = table["trait_impls"][poll["src"]["TraitImpl"]["impl_ref"]["id"]]
    cast, resumed = [rhs["UnaryOp"] for _, rhs in values(poll["body"], "Assign")
                     if "UnaryOp" in rhs]
    block = poll["body"]["Structured"]["body"]
    extra = next(s for s in block["statements"] if list(values(s, "Transmute")))
    calls = [x["call"] for x in values(poll["body"], "Call")]
    wrap = calls[-1]
    wrapping_method = table["fun_decls"][wrap["func"]["Regular"]["kind"]["Fun"]]
    control = next(values(sync["body"], "Call"))["call"]
    phase = next(x for x in values(poll["body"], "SetDiscriminant") if x[1] == 1)

    def operand(call):
        return call["args"][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]

    return (
        ("version", document, "charon_version", "0.1.336", "expected a complete"),
        ("partial", document, "has_errors", True, "expected a complete"),
        ("crate", document["translated"], "crate_name", "fake", "wrong async crate"),
        ("source", plan, "source_sha256", "0" * 64, "source digest mismatch"),
        ("await-after", plan["tasks"][0], "await_after", 1, "wrong operation order"),
        ("poll-name", poll["item_meta"]["name"]["Untagged"]["elem"]["Ident"],
         0, "other", poll_error),
        ("dispatch", implementation["methods"][0]["skip_binder"], "id", sync["def_id"],
         "invalid generated Future"),
        ("context-input", cast[1]["Move"]["kind"], "Local", 1,
         "invalid task-context argument conversion"),
        ("resume-field", resumed[1]["Copy"][0]["kind"]["Projection"][1]["Field"], 1, 1,
         "invalid resumed task-context conversion"),
        ("extra-transmute", block, "statements", [extra, *block["statements"]],
         "unexpected task-context conversion count"),
        ("callee", calls[2]["func"]["Regular"]["kind"], "Fun",
         calls[0]["func"]["Regular"]["kind"]["Fun"], "unexpected async or intrinsic call"),
        ("owner", wrapping_method["src"]["InherentImpl"], "self_ty", {"Untagged": {"Scalar": "Bool"}},
         "invalid u32 operation"),
        ("return", operand(wrap), 1, "2", "async return operations differ"),
        ("control", operand(control), 1, "2", "synchronous operations differ from plan"),
        ("phase", phase, 1, 0, "LLBC differs from the canonical"),
    )


def sequence_edits(body, task):
    canonical = "LLBC differs from the canonical"
    statements = body["statements"]
    states = next(values(body, "Switch"))
    resumed = states["branches"][4]
    calls = [s["kind"]["Call"] for s in statements if "Call" in s["kind"]]
    first_poll, second_poll = calls[1], calls[4]
    resumed_calls = [s["kind"]["Call"] for s in resumed["statements"] if "Call" in s["kind"]]
    field, = [rhs["UnaryOp"][1]["Copy"][0]["kind"]["Projection"][1]["Field"]
              for _, rhs in values(resumed, "Assign") if "UnaryOp" in rhs]
    other = "wrapping_sub" if task["combine"] == "wrapping_add" else "wrapping_add"
    yield ("input-order", task, "input", task["input"][::-1], "unsupported async task plan")
    yield ("combine", task, "combine", other, "unexpected async or intrinsic call")
    yield ("sequence-suffix", task, "ops", [{"op": "wrapping_add", "operand": 1}],
           "async return operations differ")
    yield ("skip-first-resume", states["data"]["branches"][3], 1, 4, canonical)
    yield ("second-phase", next(x for x in values(resumed, "SetDiscriminant") if x[1] == 4),
           1, 3, canonical)
    yield ("second-context", field, 1, 1, "invalid resumed task-context conversion")
    yield ("second-host-poll", second_poll["call"]["func"]["Regular"]["kind"], "Fun",
           calls[0]["call"]["func"]["Regular"]["kind"]["Fun"], "unexpected async host poll")

    # The first value lives in the frame across Suspend1. Exercise both
    # copies of the return path, even when the chosen operation commutes.
    saved, = [(dst, rhs) for dst, rhs in values(body, "Assign")
              if dst["ty"] == U32 and "Projection" in dst["kind"]]
    yield ("lost-first-value", saved[0], "kind", saved[1]["Use"][0]["Copy"][0]["kind"], canonical)
    combine = calls[-1]["call"]
    yield ("combine-order", combine, "args", combine["args"][::-1], canonical)
    args = resumed_calls[-1]["call"]["args"]
    yield ("resumed-value", args, 0, args[1], canonical)

    # The unpolled receiver is live on cancellation while awaiting the
    # first reply. Poll LLBC exposes this ownership flag and unwind edges,
    # but not the external executor's cancellation operation.
    live, = [rhs["Use"][0]["Const"]["Untagged"]["kind"] for _, rhs in values(body, "Assign")
             if list(values(rhs, "Bool")) == [True]]
    yield ("cancel-unpolled-receiver", live, "Bool", False, canonical)
    i, j = [i for i, s in enumerate(statements) if "Drop" in s["kind"]]
    reordered = list(statements)
    reordered[i], reordered[j] = reordered[j], reordered[i]
    yield ("normal-drop-order", body, "statements", reordered, canonical)
    yield ("missing-first-drop", body, "statements", statements[:i] + statements[i + 1:],
           "unexpected receiver drop count")
    active, unpolled = values(first_poll["on_unwind"], "Drop")
    yield ("unwind-drop-target", active, "place", unpolled["place"], canonical)
    guard = next(values(first_poll["on_unwind"], "Switch"))
    yield ("cleanup-guard", guard["data"]["branches"][0], 1, 0, canonical)
    yield ("missing-second-cleanup", second_poll, "on_unwind", None, "unexpected receiver drop count")


def single_task_edits(document, plan):
    table = declarations(document)
    task, = plan["tasks"]
    kind = task["kind"]
    frames = (d for d in table["type_decls"] if d and "Coroutine" in d["src"])
    frame, = frames
    poll = table["fun_decls"][frame["src"]["Coroutine"]["info"]["resume"]["id"]]
    body = poll["body"]["Structured"]["body"]
    cast = next(s for s in body["statements"] if list(values(s, "Transmute")))
    phase_id = 1 if kind == "noawait" else 3
    phase = next(x for x in values(body, "SetDiscriminant") if x[1] == phase_id)
    yield ("state-name", frame["kind"]["Enum"][phase_id], "name", "BadState",
           "invalid coroutine states")
    yield ("extra-transmute", body, "statements", [cast, *body["statements"]],
           "unexpected task-context conversion count")
    yield ("phase", phase, 1, 0, "LLBC differs from the canonical")
    if kind in {"pending_once", "wake_once"}:
        child, = [f for f in table["fun_decls"]
                  if f and f["item_meta"]["is_local"] and len(path(f)) == 3]
        block = child["body"]["Structured"]["body"]
        set_flag, = [rhs["Use"][0]["Const"]["Untagged"]["kind"]
                     for _, rhs in values(block, "Assign") if list(values(rhs, "Bool")) == [True]]
        calls = [c["call"]["func"]["Regular"]["kind"] for c in values(block, "Call")]
        yield ("child-flag", set_flag, "Bool", False, "LLBC differs from the canonical")
        yield ("child-transmute", block, "statements", [cast, *block["statements"]],
               "unexpected transmute outside generated task context")
        # Remove the wake-by-reference call, or repeat deref rather than deref_mut.
        yield ("child-call", calls[-2], "Fun", calls[-3]["Fun"], "invalid child wake sequence")
    elif kind == "sequence":
        yield from sequence_edits(body, task)
    elif kind == "controlled":
        calls = [c["call"]["func"]["Regular"]["kind"] for c in values(body, "Call")]
        drops = list(values(body, "Drop"))
        host = table["fun_decls"][calls[2]["Fun"]]
        ty = host["src"]["TraitImpl"]["trait_ref"]["generics"]["types"][0]["Untagged"]["Adt"]
        receiver = table["type_decls"][ty["id"]]
        yield ("host-receiver", receiver["item_meta"], "is_local", True, "unexpected async host receiver")
        yield ("host-poll", calls[2], "Fun", calls[0]["Fun"], "unexpected async host poll")
        yield ("unwind-drop-kind", drops[0], "kind", "Imprecise", "unexpected receiver drop")
        yield ("normal-drop-target", drops[-1]["fn_ptr"]["kind"], "Fun", calls[2]["Fun"],
               "unexpected receiver drop")
        yield ("missing-drop", body, "statements",
               [s for s in body["statements"] if "Drop" not in s["kind"]], "unexpected receiver drop count")
    elif kind == "never":
        calls = [c["call"]["func"]["Regular"]["kind"] for c in values(body, "Call")]
        yield ("pending-forever", calls[0], "Fun", calls[1]["Fun"], "unexpected async or intrinsic")
        yield ("fabricated-return", task, "ops", [{"op": "wrapping_add", "operand": 1}],
               "async return operations differ")


def changes(document, plan):
    if document["charon_version"] == INDEXED:
        # Keep wrapper edits on the wire document. Declaration edits below
        # must also reach its actual Ok payload, including for canonical replay.
        slots = document["translated"]["fun_decls"]
        index = next(i for i, item in enumerate(slots) if "Ok" in item)
        saved = slots[index]
        slots[index] = {**saved, "Err": None}
        yield "ambiguous slot", "invalid fun_decls slot"
        slots[index] = {"Err": {"name": saved["Ok"]["item_meta"]["name"], "reason": "Error"}}
        yield "failed declaration", "unexpected fun_decls error"
        slots[index] = saved
    edits = ready_edits if plan["tasks"][0]["kind"] == "ready" else single_task_edits
    for label, target, key, replacement, diagnostic in edits(document, plan):
        previous = target[key]
        if previous == replacement:
            raise AssertionError(f"Trivial async edit {label}")
        target[key] = replacement
        yield label, diagnostic
        target[key] = previous


def verify_rejections(llbc, plan, charon, source=None):
    """Reuse the original checked async fixture and require the expected refusal for each edit."""
    document = read(Path(llbc))
    report = read(Path(plan))
    count = 0
    for label, diagnostic in changes(document, report):
        try:
            validate(document, report, Path(charon).resolve(), source)
        except ValueError as error:
            if diagnostic not in str(error):
                raise AssertionError(f"Unexpected async failure for {label}: {error}") from error
            count += 1
        else:
            raise AssertionError(f"Accepted malformed async evidence for {label}")
    print(f"Rejected {count} malformed upstream async translations")


def step_results(function):
    return [x["Use"][0]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
            for dst, x in values(function["body"], "Assign")
            if dst["kind"] == {"Local": 0} and "Use" in x and "Const" in x["Use"][0]]


def model_edits(model, plan):
    """Corrupt the pinned model alone, leaving the canonical coroutine intact."""
    task, = plan["tasks"]
    name, kind = task["name"], task["kind"]
    functions = roots(declarations(model))
    returns = step_results(functions[name + "_step"])
    eager = kind in ("ready", "noawait")
    initial, = [v for v in returns if v[1] == ("2" if eager else "1")]
    yield ("initial poll", initial, 1, "0", "completion differs" if eager else "suspension differs")
    if kind in ("sequence", "controlled"):
        latest = "6" if kind == "sequence" else "4"
        signal, = [v for v in returns if v[1] == latest]
        yield ("delivery", signal, 1, "0", "delivery differs")
        register = next(values(functions[name + "_register"]["body"], "BinaryOp"))
        guard = register[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
        yield ("registration", guard, 1, "3" if kind == "sequence" else "0", "registration differs")
    if kind == "wake_once":
        condition = next(values(functions[name + "_wake"]["body"], "BinaryOp"))
        guard = condition[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
        yield ("missing wake", guard, 1, "2", "wake differs")
    if kind == "sequence":
        call, = values(functions[name]["body"], "Call")
        yield ("swapped operands", call["call"], "args", call["call"]["args"][::-1], "continuation differs")
        return
    for label in [*plan["synchronous"], *([name] if task["ops"] else [])]:
        operation = next(values(functions[label]["body"], "Call"))["call"]
        arg = operation["args"][1]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
        expected = "continuation differs" if label == name else "synchronous control differs"
        yield ("changed " + label, arg, 1, str(int(arg[1]) ^ 1), expected)


def verify_bridge_rejections(module, companion):
    source, model, plan = (read(module.with_suffix(s)) for s in (".upstream.llbc", ".llbc", ".async.json"))
    check_bridge(source, model, plan)
    count = 0

    def reject(label, reason):
        nonlocal count
        try:
            check_bridge(source, model, plan)
        except ValueError as error:
            if reason not in str(error):
                raise AssertionError(f"Wrong poll comparison failure for {label}: {error}") from error
            count += 1
            return
        raise AssertionError(f"Accepted corrupted poll comparison for {label}")

    # Reuse upstream edits where the affected branch is live with fresh channels.
    kind = plan["tasks"][0]["kind"]
    for label, _ in changes(source, plan):
        if label in ("phase", "second-phase"):
            reject(label, "completion differs" if kind in ("noawait", "ready") else "suspension differs")
        elif label == "child-flag":
            reject(label, "wake differs" if kind == "wake_once" else "suspension differs")
        elif label in ("skip-first-resume", "lost-first-value", "resumed-value", "normal-drop-order"):
            reject(label, "absent or moved slot")
    for label, target, key, replacement, reason in model_edits(model, plan):
        previous = target[key]
        if previous == replacement:
            raise AssertionError(f"Trivial model edit {label}")
        target[key] = replacement
        reject(label, reason)
        target[key] = previous
    print(f"Rejected {count} corrupted async poll comparisons")
    verify_drop_rejections(source, model, plan, companion)


def drop_edits(source, model, plan, companion):
    task, = plan["tasks"]
    name, kind = task["name"], task["kind"]
    step = roots(declarations(model))[name + "_step"]
    for value in step_results(step):
        if value[1] == "3":
            yield ("ignored cancellation", value, 1, "0", "wrong cancel step")
    if kind == "noawait":
        frame, = [d for d in declarations(companion)["type_decls"] if d and "Coroutine" in d["src"]]
        yield ("frame layout", frame["kind"]["Enum"][0], "name", "Wrong", "coroutine layout changed")
    if kind not in ("controlled", "sequence"):
        return
    destroy, _ = linked_methods(source, companion, plan)[name]
    dispatch = next(values(destroy["body"], "Switch"))
    waiting = dispatch["branches"][1 if kind == "controlled" else 2]
    statements = waiting["statements"]
    reason = "phase 1 dropped [], expected [0]" if kind == "controlled" else "phase 5 dropped [], expected [1]"
    yield ("lost active receiver", waiting, "statements",
           [s for s in statements if "Drop" not in s["kind"]], reason)
    if kind != "sequence":
        return
    fresh = dispatch["branches"][0]
    statements = list(fresh["statements"])
    i, j = [i for i, s in enumerate(statements) if "Drop" in s["kind"]]
    statements[i], statements[j] = statements[j], statements[i]
    yield ("reversed fresh drops", fresh, "statements", statements, "phase 0 dropped [1, 0]")
    yield ("duplicate fresh drop", fresh["statements"], j, fresh["statements"][i], "absent or moved slot")
    yield ("repeated completed drop", dispatch["data"], "fallback", 2, "absent or moved slot")


def verify_drop_rejections(source, model, plan, companion):
    check_drops(source, model, plan, companion)
    count = 0

    def reject(label, expected):
        nonlocal count
        # None of these changes should be detected by normal polls alone.
        check_bridge(source, model, plan)
        try:
            check_drops(source, model, plan, companion)
        except ValueError as error:
            if expected not in str(error):
                raise AssertionError(f"Wrong destruction failure for {label}: {error}") from error
            count += 1
            return
        raise AssertionError(f"Accepted corrupted coroutine destruction for {label}")

    if plan["tasks"][0]["kind"] == "sequence":
        for label, _ in changes(source, plan):
            if label == "cancel-unpolled-receiver":
                reject(label, "phase 1 dropped [0], expected [0, 1]")
    for label, target, key, replacement, expected in drop_edits(source, model, plan, companion):
        previous = target[key]
        if previous == replacement:
            raise AssertionError(f"Trivial destruction edit {label}")
        target[key] = replacement
        reject(label, expected)
        target[key] = previous
    counts = {"noawait": 2, "ready": 1, "pending_once": 1, "wake_once": 1, "never": 1,
              "controlled": 4, "sequence": 10}
    if count != counts[plan["tasks"][0]["kind"]]:
        raise AssertionError("missing destruction control or changed fixture")
    print(f"Rejected {count} corrupted destruction comparisons")
