"""Compare closed scalar closures and check the evidence erased by conversion."""

from llbc import llbc_decls, llbc_path
from functools import partial
import json

from test_validation import require_rejection
from validation_timing import TIMINGS
from verify_local_loans import verify as verify_local_loans

EXPORTS = {
    "closures": ["direct", "captured", "generic", "once", "mapped", "chained",
                 "chained_closure", "filtered", "tests", "fallback", "flag",
                 "running", "tally", "tally_fields", "bumped", "selected_bump"],
    "aeneas_closure_fixture": ["direct", "captured", "chained", "picked"],
    "closure_copies": ["snapshot", "copied", "private_call", "eager", "lazy",
                       "borrowed_state", "moved_state", "repeated", "empty_pack", "pair_pack"],
}


def body(table, name):
    decl, = (d for d in llbc_decls(table["fun_decls"]) if d and llbc_path(d["item_meta"]["name"])[-1] == {"Ident": [name, 0]})
    return decl["body"]["Structured"]["body"]["statements"]


def alter(changes):
    for label, obj, key, new, reason in changes:
        old = obj[key]
        if old == new:
            raise ValueError(f"Mutation {label} did not change the input")
        obj[key] = new
        yield label, reason
        obj[key] = old


def mutable_mutations(table):
    refs = [s["kind"]["Assign"][1]["Ref"] for s in body(table, "tally_fields")
            if "Assign" in s["kind"] and "Ref" in s["kind"]["Assign"][1]]
    first, second = (r for r in refs if r["kind"] == "Mut")
    helper_call, = (s["kind"]["Call"] for s in body(table, "running") if "Call" in s["kind"])
    running_state = helper_call["call"]["args"][0]["Move"]["ty"]["Untagged"]["Adt"]["id"]
    callback_id = table["type_decls"][running_state]["Ok"]["src"]["Closure"]["info"]["closure_body"]["id"]
    callback = table["fun_decls"][callback_id]["Ok"]["body"]["Structured"]["body"]["statements"]
    write = next(s["kind"]["Assign"][0] for s in callback
                 if "Assign" in s["kind"] and "Projection" in s["kind"]["Assign"][0]["kind"])
    # Redirect the first write to the shared capture of k, also a u32.
    access = write["kind"]["Projection"][0]["kind"]["Projection"][1]["Field"]
    if access != [None, 0]:
        raise ValueError("Missing expected first mutable capture")
    yield from alter([
        ("alias", second, "place", first["place"], "overlapping or escaping mutable closure captures"),
        ("shared-write", access, 1, 1, "overlapping or escaping mutable closure captures"),
        ("cleanup", helper_call["on_unwind"]["statements"][-1], "kind", "Return",
         "mutable closure requires cleanup-free calls"),
    ])


def mutations(table):
    functions = llbc_decls(table["fun_decls"])
    statements = body(table, "captured")
    calls = [s["kind"]["Call"] for s in statements if "Call" in s["kind"]]
    callee = functions[calls[0]["call"]["func"]["Regular"]["kind"]["Fun"]]
    method = callee["src"]["TraitImpl"]
    state_id = method["trait_ref"]["generics"]["types"][0]["Untagged"]["Adt"]["id"]
    state = table["type_decls"][state_id]["Ok"]
    impl = table["trait_impls"][method["impl_ref"]["id"]]["Ok"]
    receiver = calls[0]["call"]["args"][0]["Move"]
    other = calls[1]["call"]
    helper = next(s["kind"]["Call"]["call"]["func"]["Regular"]
                  for s in body(table, "generic") if "Call" in s["kind"])
    witness = helper["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
    drop = next(s["kind"]["Drop"]["fn_ptr"]["kind"]["Trait"][0]
                for s in body(table, "apply") if "Drop" in s["kind"])
    option, = (s["kind"]["Call"]["call"]["func"]["Regular"] for s in body(table, "mapped")
               if "Call" in s["kind"] and s["kind"]["Call"]["call"]["func"]["Regular"]["generics"]["types"])
    map_impl = functions[option["kind"]["Fun"]]
    destructor = option["generics"]["trait_refs"][1]["skip_binder"]["Untagged"]["kind"]["BuiltinOrAuto"]
    identity = "inconsistent closure implementation identity"
    yield from alter([
        ("default", method, "reuses_default", True, identity),
        ("impl", impl, "is_negative", True, identity),
        ("method", impl["methods"][0]["skip_binder"], "id",
         other["func"]["Regular"]["kind"]["Fun"], identity),
        ("witness", witness, "id", method["impl_ref"]["id"], "invalid closure implementation witness"),
        ("drop", drop["Untagged"]["kind"]["BuiltinOrAuto"], "builtin_data", "TrackedDestruct",
         "expected untracked destruction of the closure parameter"),
        ("option-abi", map_impl["signature"], "is_unsafe", True, "invalid standard Option combinator declaration"),
        ("option-drop", destructor, "builtin_data", "UntrackedDestruct", "invalid scalar Option closure evidence"),
        ("mutable", state["kind"]["Struct"][0]["ty"]["Untagged"]["Ref"], 2, "Mut",
         "closure captures must be scalars or shared scalar references"),
        ("receiver", receiver["kind"], "Local", other["args"][0]["Move"]["kind"]["Local"],
         "closure local type mismatch"),
    ])

    # A write through the original local would invalidate the shared snapshot.
    borrowed = next(s["kind"]["Assign"][1]["Ref"]["place"] for s in statements
                    if "Assign" in s["kind"] and "Ref" in s["kind"]["Assign"][1])
    first_call = next(i for i, s in enumerate(statements) if "Call" in s["kind"])
    statements.insert(first_call, {"kind": {"Assign": [borrowed, {"Use": [{"Move": borrowed}, "Yes"]}]}})
    yield "reassignment", "a shared capture may not be reassigned"


def verify_shared_closures(root, bundle, env, temp):
    work = temp / "shared-closures"
    work.mkdir()
    run = partial(TIMINGS.run, cwd=root, env=env, check=True)
    emitter = root / "target/emitter/debug/llbc-emit-js"

    def emit(case, names, *, sliced=False):
        source = work / f"{case}.llbc"
        selectors = [f"--start-from=crate::{name}" for name in names] if sliced else []
        fixture = "closures" if sliced else case
        bindings = work / f"{case}.json"
        bindings.write_text(json.dumps({"export_only": names}))
        run([bundle / "charon", "rustc", "--preset=aeneas", "--sysroot=default", "--no-dedup-serialized-ast",
             *selectors, f"--dest-file={source}", "--", "--crate-type=lib", "--edition=2024", "-C", "overflow-checks=on",
             "--out-dir", work, root / f"tools/{fixture}.rs"])
        run([emitter, source, work / f"{case}.mjs", bindings])
        if not (work / f"{case}.d.mts").read_text().strip():
            raise ValueError(f"Missing declarations for {case}")

    for case, names in EXPORTS.items():
        emit(case, names)
    # Keep complete fixtures for differential checks. Also check exact
    # Charon selections so each refusal only reparses the relevant roots.
    cuts = {"readonly": ["captured", "generic", "mapped"], "mutable_calls": ["running", "tally_fields"],
            "loans": ["bumped", "selected_bump"]}
    for group, names in cuts.items():
        emit(group, names, sliced=True)
    native = work / "native"
    run(["rustc", "--edition=2024", "-C", "overflow-checks=on", "tools/closures_shared_native.rs", "-o", native])
    oracle = run([native], capture_output=True)
    run(["node", "tools/verify_closures_shared.mjs", work, json.dumps(EXPORTS), json.dumps(cuts)],
        input=oracle.stdout, timeout=30)
    verify_local_loans(root, work / "loans.llbc", work / "loans.json")
    for group, changes in [("readonly", mutations), ("mutable_calls", mutable_mutations)]:
        bindings = work / f"{group}.json"
        doc = json.loads((work / f"{group}.llbc").read_bytes())
        for label, reason in changes(doc["translated"]):
            changed = work / f"{label}.llbc"
            changed.write_text(json.dumps(doc))
            out = changed.with_suffix(".mjs")
            refusal = run([emitter, changed, out, bindings],
                          check=False, text=True, capture_output=True)
            require_rejection(refusal, label, diagnostic=reason)
            if out.exists() or out.with_suffix(".d.mts").exists():
                raise ValueError(f"Refused {label} published an output")
