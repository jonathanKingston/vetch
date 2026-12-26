"""Exercise the slot and alias checks needed before shared scalar inlining."""
from llbc import llbc_decls, llbc_path
import json
from pathlib import Path
import tempfile

from test_validation import require_rejection
from validation_timing import TIMINGS


def edits(table, quickstart):
    def body(name):
        entry, = (d for d in llbc_decls(table["fun_decls"]) if d and d["item_meta"]["is_local"]
                  and llbc_path(d["item_meta"]["name"])[-1] == {"Ident": [name, 0]})
        return entry["body"]["Structured"]

    caller = body("play" if quickstart else "selected_bump")
    count = len(caller["locals"]["locals"])
    call = [s["kind"]["Call"] for s in caller["body"]["statements"] if "Call" in s["kind"]][-1]
    # The earlier expansion has created a temporary here. It must never
    # be visible to a place or unwind block from the original caller.
    yield "write-past-original", call["dest"]["kind"], "Local", count
    cleanup = next(s["kind"] for s in call["on_unwind"]["statements"] if "StorageDead" in s["kind"])
    yield "cleanup-past-original", cleanup, "StorageDead", count
    yield "stale-region", call["call"]["func"]["Regular"]["generics"]["regions"][0], "Body", caller["bound_body_regions"]

    block = body("apply" if quickstart else "bump_read")["body"]
    steps = block["statements"]
    yield "missing-result-storage", block, "statements", steps[1:]
    yield "duplicate-result-storage", block, "statements", steps[:1] + steps
    for formal in (1, 2):
        dead = next(i for i, s in enumerate(steps) if s["kind"] == {"StorageDead": formal})
        early = steps[:1] + [steps[dead]] + steps[1:dead] + steps[dead + 1:]
        yield f"early-release-{formal}", block, "statements", early

    if quickstart:
        switch = next(s["kind"]["Switch"] for s in steps if "Switch" in s["kind"])
        branches = switch["data"]["branches"]
        yield "missing-arm", branches[1], 1, branches[0][1]
        for i, path in enumerate([block, *switch["branches"]]):
            before = path["statements"]
            for j, s in enumerate(before):
                if "Assign" in s["kind"] and s["kind"]["Assign"][0]["kind"] == {"Local": 0}:
                    yield f"missing-return-{i}", path, "statements", before[:j] + before[j + 1:]
    else:
        read = body("read")["body"]["statements"]
        copy = read[1]["kind"]["Assign"][1]["Use"][0]["Copy"]
        yield "missing-copy", copy, 1, None
        yield "wrong-implementor", copy[1]["Untagged"]["trait_decl_ref"]["generics"]["types"], 0, {
            "Untagged": {"Scalar": "Bool"}}
        yield "missing-reborrow", read[2], "kind", {"StorageDead": 0}
        straight = body("bumped")["body"]["statements"]
        alias = [s["kind"]["Assign"] for s in straight
                 if "Assign" in s["kind"] and s["kind"]["Assign"][1].get("Ref", {}).get("kind") == "Mut"][-1]
        yield "named-borrow-kind", alias[1]["Ref"], "kind", "Shared"
        yield "named-borrow-metadata", alias[1]["Ref"], "ptr_metadata", None


def verify(root, llbc, bindings, *, quickstart=False):
    doc = json.loads(llbc.read_bytes())
    emitter = root / "target/emitter/debug/llbc-emit-js"
    count = 0
    with tempfile.TemporaryDirectory(dir=llbc.parent) as scratch:
        changed = Path(scratch) / "loan.llbc"
        output = changed.with_suffix(".mjs")
        for label, obj, key, new in edits(doc["translated"], quickstart):
            previous = obj[key]
            if previous == new:
                raise ValueError(f"mutation {label} did not change the input")
            obj[key] = new
            changed.write_text(json.dumps(doc, separators=(",", ":")))
            obj[key] = previous
            result = TIMINGS.run([emitter, changed, output, bindings], cwd=root, text=True,
                                 capture_output=True, check=False, timeout=30)
            require_rejection(result, label, diagnostic="unsupported local mutable helper or escaping loan")
            if output.exists() or output.with_suffix(".d.mts").exists():
                raise ValueError(f"invalid local loan published output for {label}")
            count += 1
    print(f"Rejected {count} invalid local loans in {llbc.stem}.")
