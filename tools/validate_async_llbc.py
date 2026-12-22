#!/usr/bin/env python3
"""Cross-check opt-in Charon evidence for the closed async subset.

No result from this checker goes to the Vetch LLBC decoder or authorizes a
pointer conversion. The trusted inputs are the source plan and the explicitly
selected Charon binary. Only identifier and integer tokens from a fixed grammar
are used in the independently generated reference crate.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile


INDEXED = "0.1.343"
REVISIONS = {
    "0.1.341": "f981ec142c425fd41aa6b1087112af0cb55c9409",
    INDEXED: "bea3fcc27f625ee05ffe2a1acd1d761e8d2f32b9",
}
CRATE = "vetch_async"
HOST = "vetch_async_host"
HOST_SOURCE = Path(__file__).resolve().parents[1] / "examples/async-proof-spike/async_host.rs"
U32 = {"Untagged": {"Scalar": {"Integer": {"Unsigned": "U32"}}}}
UNIT = {"Untagged": {"Adt": {"id": 0, "builtin": "Tuple", "generics": {
    "types": [], "regions": [], "trait_refs": [], "const_generics": []}}}}
ONCE = {"pending_once", "wake_once"}
RECEIVERS = {"controlled", "sequence"}
WRAPPING = {"wrapping_add", "wrapping_sub", "wrapping_mul"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), "duplicate JSON key")
    return result


def read(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique)


def ident(name):
    require(isinstance(name, str) and name not in {"then", "_"}
            and re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]*", name),
            "invalid Rust identifier")
    return name


def values(node, key):
    if isinstance(node, dict):
        if key in node:
            yield node[key]
        node = node.values()
    elif not isinstance(node, list):
        return
    for child in node:
        yield from values(child, key)


def path(item):
    link = item["item_meta"]["name"]
    parts = []
    while link is not None:
        step = link["Untagged"]
        elem = step["elem"]
        if "Ident" in elem:
            name, disambiguator = elem["Ident"]
            require(disambiguator == 0, "ambiguous definition path")
            parts.append(name)
        else:
            parts.append("<impl>" if "Impl" in elem else "<builtin>")
        link = step["parent"]
    return tuple(reversed(parts))


class IndexedTable(dict):
    """A view of the 0.1.343 slots. Only the raw document goes to semantic_document."""


def declarations(document):
    raw = document["translated"]
    if document["charon_version"] != INDEXED:
        return raw
    # A NotUsed entry reserves its original index. Never renumber items,
    # fabricate missing declarations or synthesize a second name witness.
    require("item_names" not in raw, "mixed upstream declaration formats")
    table = IndexedTable(raw)
    for field in ("type_decls", "fun_decls", "global_decls", "trait_decls", "trait_impls"):
        require(isinstance(raw.get(field), list), f"missing upstream {field}")
        slots = []
        for i, entry in enumerate(raw[field]):
            require(isinstance(entry, dict) and len(entry) == 1, f"invalid {field} slot")
            if "Err" in entry:
                error = entry["Err"]
                require(isinstance(error, dict) and set(error) == {"name", "reason"}
                        and error["reason"] == "NotUsed" and isinstance(error["name"], dict),
                        f"unexpected {field} error")
                slots.append(None)
            else:
                item = entry.get("Ok")
                require(isinstance(item, dict) and type(item.get("def_id")) is int and item["def_id"] == i
                        and isinstance(item.get("item_meta"), dict) and item["item_meta"].get("has_errors") is False,
                        f"invalid {field} definition")
                slots.append(item)
        table[field] = slots
    return table


def declaration(table, kind, index):
    field = {"Fun": "fun_decls", "Type": "type_decls",
             "TraitDecl": "trait_decls", "TraitImpl": "trait_impls"}[kind]
    require(type(index) is int and 0 <= index < len(table[field]), f"unknown {kind}")
    item = table[field][index]
    require(item and item["def_id"] == index and item["item_meta"]["has_errors"] is False,
            f"invalid {kind} declaration")
    if not isinstance(table, IndexedTable):
        names = [x["value"] for x in table["item_names"] if x["key"] == {kind: index}]
        require(names == [item["item_meta"]["name"]], f"unresolved {kind} definition path")
    return item


def nominal(table, ty):
    return path(declaration(table, "Type", ty["Untagged"]["Adt"]["id"]))


def signature(inputs, result):
    return {"inputs": inputs, "output": result, "is_unsafe": False,
            "is_variadic": False, "abi": "Rust"}


def check_context(table, body, resumes):
    """Only the compiler's argument -> ResumeTy and ResumeTy -> poll argument."""
    def context(ty):
        target = ty["Untagged"]["Adt"]
        return (nominal(table, ty) == ("core", "task", "wake", "Context")
                and len(target["generics"]["regions"]) == 1)

    def borrowed(ty):
        _, pointee, access = ty["Untagged"]["Ref"]
        return access == "Mut" and context(pointee)

    def non_null(ty):
        args = ty["Untagged"]["Adt"]["generics"]["types"]
        return (nominal(table, ty) == ("core", "ptr", "non_null", "NonNull")
                and len(args) == 1 and context(args[0]))

    casts = [(dest, rhs["UnaryOp"]) for dest, rhs in values(body, "Assign")
             if "UnaryOp" in rhs]
    count = 1 + resumes
    require(len(casts) == len(list(values(body, "Transmute"))) == count,
            "unexpected task-context conversion count")
    dest, (cast, operand) = casts[0]
    arg = operand["Move"]
    require(arg["kind"] == {"Local": 2} and borrowed(arg["ty"])
            and non_null(cast["Cast"]["Transmute"]) and non_null(dest["ty"]),
            "invalid task-context argument conversion")
    for dest, (cast, operand) in casts[1:]:
        field, _ = operand["Copy"]
        resume, projection = field["kind"]["Projection"]
        require(projection == {"Field": [None, 0]}
                and nominal(table, resume["ty"]) == ("core", "future", "ResumeTy")
                and non_null(field["ty"]) and borrowed(cast["Cast"]["Transmute"])
                and borrowed(dest["ty"]), "invalid resumed task-context conversion")


def checked_method(table, function, trait, source):
    slot = function["src"]["TraitImpl"]
    impl = declaration(table, "TraitImpl", slot["impl_ref"]["id"])
    owner = declaration(table, "TraitDecl", impl["impl_trait"]["id"])
    require(impl["src"] == source and path(owner) == trait
            and owner["item_meta"]["lang_item"] == trait[-1]
            and slot["item_id"] == 0 and slot["reuses_default"] is False
            and slot["trait_ref"] == impl["impl_trait"]
            and impl["methods"][0]["skip_binder"]["id"] == function["def_id"],
            "invalid child trait dispatch")
    return slot["trait_ref"]["generics"]["types"]


def receiver_input(table, constructor, poll, sequence):
    """Check the opaque host interface, including normal and unwind drops.

    The registered waker lives in the reviewed host library. Its behavior
    is exercised by the native tests and cannot be inferred from this LLBC.
    """
    receiver = constructor["signature"]["inputs"][0]
    item = declaration(table, "Type", receiver["Untagged"]["Adt"]["id"])
    require(path(item) == (HOST, "Receiver") and item["src"] == "Normal"
            and item["kind"] == "Opaque" and item["item_meta"]["opacity"] == "Foreign"
            and item["item_meta"]["is_local"] is False, "unexpected async host receiver")
    calls = list(values(poll["body"], "Call"))
    # Structured LLBC duplicates the second continuation on immediate
    # completion of the first poll and on resuming from Suspend1.
    if sequence:
        require(len(calls) == 10, "unexpected two-receiver call count")
    method = declaration(table, "Fun", calls[2]["call"]["func"]["Regular"]["kind"]["Fun"])
    require(path(method) == (HOST, "<impl>", "poll") and method["body"] == "Opaque"
            and (not sequence or all(calls[i]["call"]["func"]["Regular"]["kind"]
                                     == {"Fun": method["def_id"]} for i in (5, 8)))
            and checked_method(table, method, ("core", "future", "future", "Future"), "Normal")
            == [receiver, U32], "unexpected async host poll")
    drops = list(values(poll["body"], "Drop"))
    # Three normal drops and nineteen unwind sites for the two-receiver
    # tree. The full reference comparison below checks places and order.
    require(len(drops) == (22 if sequence else 3), "unexpected receiver drop count")
    destructor = declaration(table, "Fun", drops[0]["fn_ptr"]["kind"]["Fun"])
    require(path(destructor) == (HOST, "Receiver", "<impl>", "<builtin>")
            and destructor["body"] == "Opaque"
            and checked_method(table, destructor, ("core", "marker", "Destruct"), "Builtin")
            == [receiver]
            and all(drop["kind"] == "Precise" and drop["place"]["ty"] == receiver
                    and drop["fn_ptr"]["kind"] == {"Fun": destructor["def_id"]} for drop in drops),
            "unexpected receiver drop")
    return receiver


def manual_poll(table, function, kind):
    """The one controlled child future. Confirm its own dispatch and wake sequence."""
    owner, result = checked_method(table, function, ("core", "future", "future", "Future"), "Normal")
    require(path(function) == (CRATE, "<impl>", "poll")
            and nominal(table, owner)[0] == CRATE and result == U32,
            "unexpected child Future::poll implementation")
    actual = [path(declaration(table, "Fun", c["call"]["func"]["Regular"]["kind"]["Fun"]))
              for c in values(function["body"], "Call")]
    pin = ("core", "pin", "<impl>")
    wake = ("core", "task", "wake", "<impl>")
    expected = [pin + ("deref",), pin + ("deref_mut",)]
    if kind == "wake_once":
        expected += [wake + ("waker",), wake + ("wake_by_ref",)]
    require(actual == [*expected, pin + ("deref",)], "invalid child wake sequence")


def expected_calls(kind, combine=None):
    if kind in {"sync", "noawait"}:
        return []
    common = [("core", "future", "into_future", "<impl>", "into_future"),
              ("core", "pin", "<impl>", "new_unchecked")]
    if kind == "sequence":
        into, pin, poll = expected_calls("controlled")
        second = [pin, poll, ("core", "num", "<impl>", combine)]
        return [into, *second, pin, poll, into, *second]
    if kind in ONCE or kind == "controlled":
        owner = HOST if kind == "controlled" else CRATE
        return [*common, (owner, "<impl>", "poll")]
    module = "pending" if kind == "never" else "ready"
    return [("core", "future", module, module), *common,
            ("core", "future", module, "<impl>", "poll")]


def operations(table, function, kind, combine=None):
    calls = []
    ops = []
    split = None
    for node in values(function["body"], "Call"):
        call = node["call"]
        method = declaration(table, "Fun", call["func"]["Regular"]["kind"]["Fun"])
        name = path(method)
        if method["item_meta"]["is_local"]:
            require(kind in ONCE, "local poll call is not admitted")
            manual_poll(table, method, kind)
        if name[:-1] != ("core", "num", "<impl>"):
            if name == ("core", "future", "ready", "ready"):
                split = len(ops)
            calls.append(name)
            continue
        require(name[-1] in WRAPPING and method["src"] == {"InherentImpl": {"self_ty": U32}}
                and method["signature"] == signature([U32, U32], U32), "invalid u32 operation")
        if kind == "sequence":
            require(len(call["args"]) == 2 and all(a["Move"]["ty"] == U32 for a in call["args"]),
                    "invalid sequence operands")
            calls.append(name)
            continue
        _, arg = call["args"]
        literal = arg["Const"]["Untagged"]
        width, number = literal["kind"]["Integer"]["Unsigned"]
        require(width == "U32" and literal["ty"] == U32 and re.fullmatch(r"[0-9]+", number)
                and 0 <= int(number) < 2**32, "invalid wrapping operand")
        ops.append({"op": name[-1], "operand": int(number)})
    require(calls == expected_calls(kind, combine), "unexpected async or intrinsic call")
    return ops, split


def poll_body(table, constructor, task):
    kind = task["kind"]
    awaits = kind != "noawait"
    result = UNIT if kind == "never" else U32
    output = constructor["signature"]["output"]
    frame = declaration(table, "Type", output["Untagged"]["Adt"]["id"])
    info = frame["src"]["Coroutine"]["info"]
    impl = declaration(table, "TraitImpl", info["trait_impl"]["id"])
    poll = declaration(table, "Fun", info["resume"]["id"])
    future = declaration(table, "TraitDecl", impl["impl_trait"]["id"])
    prefix = path(constructor)
    require(path(frame) == prefix + ("<builtin>",) and info["kind"] == "Async"
            and path(impl) == prefix + ("<impl>",) and impl["src"] == "Builtin"
            and path(poll) == path(impl) + ("poll",)
            and path(future) == ("core", "future", "future", "Future")
            and future["item_meta"]["lang_item"] == "Future", "invalid async definition identity")
    require(impl["impl_trait"]["generics"]["types"] == [output, result]
            and impl["methods"][0]["skip_binder"]["id"] == poll["def_id"]
            and poll["src"]["TraitImpl"]["impl_ref"] == info["trait_impl"]
            and poll["src"]["TraitImpl"]["trait_ref"] == impl["impl_trait"],
            "invalid generated Future::poll dispatch")
    variants = ["Unresumed", "Returned", "Panicked"] + (["Suspend0"] if awaits else [])
    if kind == "sequence":
        variants.append("Suspend1")
    require([x["name"] for x in frame["kind"]["Enum"]] == variants, "invalid coroutine states")
    inputs = [] if kind == "never" else [U32]
    if kind in RECEIVERS:
        receiver = receiver_input(table, constructor, poll, kind == "sequence")
        inputs = [receiver, receiver] if kind == "sequence" else [receiver]
    require(constructor["signature"] == signature(inputs, output)
            and nominal(table, poll["signature"]["output"]) == ("core", "task", "poll", "Poll"),
            "invalid async signature")
    resumes = 3 if kind == "sequence" else int(awaits)
    check_context(table, poll["body"]["Structured"], resumes)
    ops, split = operations(table, poll, kind, task.get("combine"))
    require(ops == task["ops"], "async return operations differ")
    return split, poll, 1 + resumes


def sequence_source(task, poll):
    """The saved value lives in the frame. Only the second binding stays named."""
    first, second = task["input"]
    locals_ = poll["body"]["Structured"]["locals"]["locals"]
    names = [x["name"] for x in locals_ if x["name"] is not None and x["ty"] == U32]
    require(len(names) == 3 and names[::2] == ["result", "result"],
            "unexpected two-receiver result bindings")
    next_value = ident(names[1])
    saved = "_vetch_saved"
    while saved in (first, second, next_value):
        saved += "_"
    return (f"pub async fn {task['name']}({first}: Receiver, {second}: Receiver) -> u32 {{"
            f"let {saved} = {first}.await; let {next_value} = {second}.await;"
            f"{saved}.{task['combine']}({next_value}) }}")


def child_source(table, kind, parent, arg):
    """Recover names, never code, from the one nominal child and its poll."""
    struct, = [d for d in table["type_decls"]
               if d and d["item_meta"]["is_local"] and d["src"] == "Normal"]
    child = ident(path(struct)[1])
    require(child not in {"std", "core", "u32", "bool", "Poll", "Pin", "Context", "Future"},
            "ambiguous future name")
    flag, word = struct["kind"]["Struct"]
    require(flag["ty"] == {"Untagged": {"Scalar": "Bool"}} and word["ty"] == U32,
            "expected one boolean and one u32 in the child future")
    seen, value = ident(flag["name"]), ident(word["name"])
    poll, = [f for f in table["fun_decls"]
             if f and f["item_meta"]["is_local"] and path(f) == (CRATE, "<impl>", "poll")]
    cx = ident(poll["body"]["Structured"]["locals"]["locals"][2]["name"])
    owner = poll["src"]["TraitImpl"]["trait_ref"]["generics"]["types"][0]
    require(nominal(table, owner) == (CRATE, child), "child poll owner mismatch")
    binding, = [ident(v["name"]) for v in parent["body"]["Structured"]["locals"]["locals"]
                if v["name"] is not None and v["ty"] == owner]

    wake = f"{cx}.waker().wake_by_ref();" if kind == "wake_once" else f"let _ = {cx};"
    declaration = f"""
use std::{{future::Future, pin::Pin, task::{{Context, Poll}}}};
pub struct {child} {{
    {seen}: bool,
    {value}: u32,
}}
impl Future for {child} {{
    type Output = u32;
    fn poll(mut self: Pin<&mut Self>, {cx}: &mut Context<'_>) -> Poll<u32> {{
        if self.{seen} {{ return Poll::Ready(self.{value}); }}
        self.{seen} = true;
        {wake}
        Poll::Pending
    }}
}}"""
    init = f"let {binding} = {child} {{ {seen}: false, {value}: {arg} }}; {binding}.await"
    return declaration, init


def check_source(file, expected_digest, source):
    # rustc drops the UTF-8 BOM and maps CRLF to LF before supplying source
    # text to Charon. Bind the original bytes first, then compare normalized text.
    text = file["contents"]
    original = Path(source).read_bytes() if source is not None else text.encode("utf-8")
    require(file["crate_name"] == CRATE and file["id"] == 0
            and isinstance(file["name"], dict) and set(file["name"]) == {"Local"}
            and isinstance(file["name"]["Local"], str)
            and hashlib.sha256(original).hexdigest() == expected_digest,
            "async source digest mismatch")
    require(original.decode("utf-8-sig").replace("\r\n", "\n") == text,
            "upstream LLBC source differs from original")


def reference_source(document, plan, source=None):
    require(set(document) == {"charon_version", "has_errors", "translated"}
            and document["charon_version"] in REVISIONS and document["has_errors"] is False,
            "expected a complete extraction from a supported Charon revision")
    table = declarations(document)
    require(table["crate_name"] == CRATE and table["preset"] == "Aeneas"
            and table["runtime_checks"]["overflow_checks"] is True, "wrong async crate or preset")
    require(set(plan) == {"schema", "source_sha256", "tasks", "synchronous", "synchronous_ops"}
            and type(plan["schema"]) is int and plan["schema"] == 1
            and isinstance(plan["tasks"], list) and plan["tasks"]
            and isinstance(plan["synchronous"], list), "invalid async plan")
    check_source(table["files"][0], plan["source_sha256"], source)
    tasks = {ident(t["name"]): t for t in plan["tasks"]}
    sync = {ident(x) for x in plan["synchronous"]}
    require(isinstance(plan["synchronous_ops"], dict) and set(plan["synchronous_ops"]) == sync,
            "incomplete synchronous operation plan")
    names = sync | tasks.keys()
    receivers = {name for name, task in tasks.items() if task["kind"] in RECEIVERS}
    require(not receivers or (len(receivers) == len(tasks) and not sync),
            "mixed receiver and ordinary task plan")
    generated = {f"{name}_{suffix}" for name in tasks for suffix in ("step", "wake", "register")}
    require(len(names) == len(plan["tasks"]) + len(plan["synchronous"])
            and names.isdisjoint(generated),
            "duplicate async plan definition")
    local = [f for f in table["fun_decls"] if f and f["item_meta"]["is_local"]]
    functions = []
    seen = set()
    conversions = 0
    child = None
    for f in local:
        if f["src"] != "Normal":
            continue
        declaration(table, "Fun", f["def_id"])
        crate, name = path(f)
        require(crate == CRATE and name not in seen and name in names,
                "unexpected local definition")
        seen.add(name)
        kind = tasks[name]["kind"] if name in tasks else "sync"
        locals_ = f["body"]["Structured"]["locals"]["locals"]
        arg = None if kind == "never" else ident(locals_[1]["name"])
        expr = arg
        binding = None
        if name in tasks:
            task = tasks[name]
            keys = {"name", "input", "kind", "ops"}
            if kind in ("ready", "controlled") and "await_binding" in task:
                keys.add("await_binding")
                binding = ident(task["await_binding"])
            if kind == "ready":
                keys.add("await_after")
            if kind == "sequence":
                keys.add("combine")
                arg = [arg, ident(locals_[2]["name"])]
                require(arg[0] != arg[1] and task.get("combine") in ("wrapping_add", "wrapping_sub"),
                        "invalid sequence input or operation")
            require(set(task) == keys and task["input"] == arg
                    and kind in {"noawait", "ready", "never", *RECEIVERS, *ONCE}
                    and isinstance(task["ops"], list),
                    "unsupported async task plan")
            split, poll, casts = poll_body(table, f, task)
            if kind == "ready":
                require(type(task["await_after"]) is int and task["await_after"] == split,
                        "wrong operation order around await")
            conversions += casts
            ops = task["ops"]
            if kind == "never":
                require(not ops, "non-returning task has return operations")
                functions.append(f"pub async fn {name}() {{ core::future::pending::<()>().await; }}")
                continue
            if kind == "controlled":
                expr = f"{arg}.await"
            if kind == "sequence":
                functions.append(sequence_source(task, poll))
                continue
            if kind in ONCE:
                prelude, expr = child_source(table, kind, poll, arg)
                require(child is None or child == prelude, "multiple child future implementations")
                child = prelude
            prefix = "pub async"
        else:
            require(f["signature"] == signature([U32], U32), "invalid synchronous control")
            ops, split = operations(table, f, kind)
            require(ops == plan["synchronous_ops"][name], "synchronous operations differ from plan")
            ops = plan["synchronous_ops"][name]
            prefix = "pub"
        suffixes = []
        for op in ops:
            require(set(op) == {"op", "operand"} and op["op"] in WRAPPING
                    and type(op["operand"]) is int and 0 <= op["operand"] < 2**32,
                    "invalid planned operation")
            suffixes.append(f".{op['op']}({op['operand']}u32)")
        if split is not None:
            expr = f"::core::future::ready({expr}{''.join(suffixes[:split])}).await"
            suffixes = suffixes[split:]
        if binding is not None:
            # Optimized MIR retains this local. Recreate it from the checked
            # plan so the normal comparison covers its definition and uses.
            expr = f"let {binding} = {expr}; {binding}"
        expr += "".join(suffixes)
        ty = "Receiver" if kind == "controlled" else "u32"
        reference = f"{prefix} fn {name}({arg}:{ty})->u32 {{ {expr} }}"
        functions.append(reference)
    if child is not None:
        functions.insert(0, child)
    if receivers:
        functions.insert(0, f"use {HOST}::Receiver;")
    require(seen == names and len(local) == len(seen) + len(tasks) + bool(child),
            "missing or extra async definitions")
    require(len(list(values(table, "Transmute"))) == conversions,
            "unexpected transmute outside generated task context")
    return "\n".join(functions) + "\n"


def semantic_document(document):
    """Mask source locations and text, preserving all LLBC operations and their order."""
    source = document["translated"]["files"][0]

    def strip(node):
        if node is source:
            return {**node, "name": {"Local": "reference.rs"}, "contents": None}
        if isinstance(node, list):
            return [strip(x) for x in node]
        if isinstance(node, dict):
            return {k: None if k in {"span", "source_text", "comments", "comments_before"}
                    else strip(v) for k, v in node.items()}
        return node
    return json.dumps(strip(document), sort_keys=True, allow_nan=False)


def validate(document, plan, charon, source=None):
    reference = reference_source(document, plan, source)
    version = subprocess.run([charon, "version"], capture_output=True, text=True,
                             timeout=15, check=True).stdout.strip()
    schema = document["charon_version"]
    require(version == f"{schema} ({REVISIONS[schema]})", "wrong upstream Charon revision")
    with tempfile.TemporaryDirectory(prefix="async-reference-") as work:
        folder = Path(work)
        (folder / "reference.rs").write_text(reference)
        extern = []
        if any(task["kind"] in RECEIVERS for task in plan["tasks"]):
            # Use the reviewed source and its repository rust-toolchain.toml,
            # including on machines with no global rustup default.
            host = folder / f"lib{HOST}.rlib"
            subprocess.run(["rustc", f"--crate-name={HOST}", "--edition=2024", "--crate-type=rlib",
                            "-C", "overflow-checks=on", "-Funsafe-code", HOST_SOURCE, "-o", host],
                           cwd=HOST_SOURCE.parent, check=True, timeout=60, capture_output=True)
            extern = ["--extern", f"{HOST}={host}"]
        output = folder / "reference.llbc"
        subprocess.run([charon, "rustc", "--preset=aeneas", "--mir=optimized",
                        "--sysroot=default", "--no-dedup-serialized-ast", f"--dest-file={output}",
                        "--", f"--crate-name={CRATE}", "--crate-type=lib", "--edition=2024",
                        "-C", "overflow-checks=on", *extern, "reference.rs"], cwd=folder, timeout=60,
                       check=True, capture_output=True)
        expected = read(output)
        require(expected["has_errors"] is False
                and semantic_document(document) == semantic_document(expected),
                "LLBC differs from the canonical optimized async reference")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("llbc", type=Path)
    parser.add_argument("plan", type=Path)
    parser.add_argument("--charon", type=Path, required=True)
    parser.add_argument("--source", type=Path, help="original Rust file including BOM or CRLF")
    args = parser.parse_args()
    try:
        validate(read(args.llbc), read(args.plan), args.charon.resolve(), args.source)
    except (ValueError, KeyError, TypeError, IndexError, AttributeError, OSError, RecursionError,
            subprocess.SubprocessError) as error:
        print(f"async LLBC validation failed: {error}", file=sys.stderr)
        return 1
    print("Validated optimized upstream async LLBC against the source plan")
    return 0


if __name__ == "__main__":
    sys.exit(main())
