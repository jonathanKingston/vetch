"""Differential compositions of borrowed byte iterators. No certificate claims."""

from llbc import llbc_decls
import json
import subprocess

from shared_range_rejections import _changes, _statements
from validation_timing import TIMINGS


def _compositions():
    """Vary the operator, closure pattern, receiver and captured scalar independently."""
    comparisons = {"eq": "==", "ne": "!=", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}
    expressions = {
        # receiver, capture type, closure body. Each consumer sees both
        # destructuring and explicit dereference across the same relation set.
        **{f"{op}_u8": ("bytes", "u8", f"{{byte}} {symbol} arg")
           for op, symbol in comparisons.items()},
        "ne_zero": ("bytes", None, "{byte} != 0"),
        "eq_star": ("bytes", None, "{byte} == b'*'"),
        "ge_u32": ("bytes", "u32", "{byte} >= arg as u8"),
        "eq_char": ("bytes", "char", "{byte} == arg as u8"),
        "ascii": ("bytes", None, "b.is_ascii()"),
        "upper": ("bytes", None, "b.is_ascii_uppercase()"),
        "lower": ("bytes", None, "b.is_ascii_lowercase()"),
        "digit": ("text", None, "b.is_ascii_digit()"),
        "eq_uscore": ("text", None, "{byte} == b'_'"),
        "find_u8": ("text", "u8", "{byte} == arg"),
    }
    for op in ("any", "all"):
        for test, (receiver, capture, template) in expressions.items():
            name = f"{receiver}_{op}_{test}"
            ty, view = ("&str", "v.as_bytes()") if receiver == "text" else ("&[u8]", "v")
            arg = f", arg: {capture}" if capture else ""
            # nom's FindToken<char> uses |i| *i == token as u8. Reverse
            # the pattern for the companion all() composition.
            deref = test in {"eq_u8", "lt_u8", "gt_u8", "eq_star", "eq_char"}
            pattern, value = ("b", "*b") if deref == (op == "any") else ("&b", "b")
            expr = template.format(byte=value)
            yield name, (f"pub fn {name}(v: {ty}{arg}) -> bool {{\n"
                         f"    {view}.iter().{op}(|{pattern}| {expr})\n}}\n")

            copied = f"{receiver}_copied_{op}_{test}"
            expr = template.format(byte="b")
            yield copied, (f"pub fn {copied}(v: {ty}{arg}) -> bool {{\n"
                           f"    {view}.iter().copied().{op}(|b| {expr})\n}}\n")

    # The needle-first equality forms are the private reference searches in
    # memchr's tests. Retain both input orders and compare with the public API.
    for relation, args, predicate in (
        ("eq_star", "v: &[u8]", "|&b| b == b'*'"),
        ("ne_zero", "v: &[u8]", "|b| *b != 0"),
        ("eq_u8", "v: &[u8], arg: u8", "|b| *b == arg"),
        ("ne_u8", "v: &[u8], arg: u8", "|&b| b != arg"),
        ("first_eq_u8", "n1: u8, haystack: &[u8]", "|&b| b == n1"),
        ("first_ne_u8", "n1: u8, haystack: &[u8]", "|b| *b != n1"),
    ):
        data = "haystack" if relation.startswith("first_") else "v"
        for method in ("position", "rposition"):
            name = f"bytes_{method}_{relation}"
            yield name, (f"pub fn {name}({args}) -> Option<usize> {{\n"
                         f"    {data}.iter().{method}({predicate})\n}}\n")

    # The two distinct shared captures match memchr 2.8.4's naive
    # memchr2 and memrchr2. Also exercise text and both argument orders.
    for receiver, ty, data in (("bytes", "&[u8]", "haystack"), ("text", "&str", "haystack.as_bytes()")):
        for order, args in (("pair", f"haystack: {ty}, n1: u8, n2: u8"),
                            ("first_pair", f"n1: u8, n2: u8, haystack: {ty}")):
            for method in ("position", "rposition"):
                name = f"{receiver}_{method}_{order}"
                yield name, (f"pub fn {name}({args}) -> Option<usize> {{\n"
                             f"    {data}.iter().{method}(|&b| b == n1 || b == n2)\n}}\n")

    # nom 7.1.3 scans for a nonzero digit and then the end of the digit
    # run in both complete and streaming recognize_float_parts. Specialize
    # the search expressions to str, preserving UTF-8 byte offsets.
    for receiver, ty, data, relation, predicate in (
        ("text", "&str", "i.as_bytes()", "ne_ascii_zero", "|c| *c != b'0'"),
        ("text", "&str", "i.as_bytes()", "eq_u8", "|&b| b == arg"),
        ("text", "&str", "i.as_bytes()", "ne_u8", "|b| *b != arg"),
        ("text", "&str", "i.as_bytes()", "outside_digits", "|c| !(*c >= b'0' && *c <= b'9')"),
        ("bytes", "&[u8]", "i", "outside_digits", "|c| !(*c >= b'0' && *c <= b'9')"),
        ("bytes", "&[u8]", "i", "outside_continuation", "|c| !(*c >= 128 && *c <= 191)"),
    ):
        arg = ", arg: u8" if relation.endswith("_u8") else ""
        for method in ("position", "rposition"):
            name = f"{receiver}_{method}_{relation}"
            yield name, (f"pub fn {name}(i: {ty}{arg}) -> Option<usize> {{\n"
                         f"    {data}.iter().{method}({predicate})\n}}\n")

    # The usize form occurs in bytecount's lane reductions after its SIMD
    # spill. Isolate the safe operation on a borrowed slice of any length.
    for width in ("u8", "u32", "usize"):
        for pattern, value, form in (("&e", "e", "copy"), ("e", "*e", "deref")):
            name = f"bytes_sum_{width}_{form}"
            projected = value if width == "u8" else f"{value} as {width}"
            yield name, (f"pub fn {name}(store: &[u8]) -> {width} {{\n"
                         f"    store.iter().map(|{pattern}| {projected}).sum()\n}}\n")
            if width != "usize":
                name = f"bytes_collect_{width}_{form}"
                yield name, (f"pub fn {name}(store: &[u8]) -> Vec<{width}> {{\n"
                             f"    store.iter().map(|{pattern}| {projected}).collect()\n}}\n")

    # Reuse all six relations for counts. Exercise the inferred i32 shift
    # width alongside u8, u32 and target-sized unsigned literals.
    for relation, kind, shift, limit in (
        ("eq", "plain", "", 42), ("ne", "plain", "", 0),
        ("lt", "shr_i32", ">> 5", 3), ("le", "shr_u32", ">> 4u32", 9),
        ("gt", "shl_usize", "<< 2usize", 64), ("ge", "shl_u8", "<< 5u8", 128),
    ):
        pattern, value = ("b", "**b") if relation in {"eq", "lt", "gt"} else ("&&b", "b")
        left = f"({value} {shift})" if shift else value
        name = f"bytes_count_{kind}_{relation}"
        yield name, (f"pub fn {name}(v: &[u8]) -> usize {{\n"
                     f"    v.iter().filter(|{pattern}| {left} {comparisons[relation]} {limit}).count()\n}}\n")


def _mutations(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])

    def load(name):
        steps = _statements(functions, name)
        site = [s["Call"] for s in steps if "Call" in s][-1]
        method = site["call"]["func"]["Regular"]
        closure_id = method["generics"]["types"][1]["Untagged"]["Adt"]["id"]
        closure = table["type_decls"][closure_id]["Ok"]
        body = functions[closure["src"]["Closure"]["info"]["closure_body"]["id"]]
        callback = [s["kind"] for s in body["body"]["Structured"]["body"]["statements"]]
        return steps, method, closure, callback

    dispatch = "byte iterator requires standard dispatch"
    loan = "expected a closed immutable byte slice consumer"
    test = "byte iterator requires an immutable comparison predicate"

    _, call, _, _ = load("bytes_all_eq_star")
    slot = functions[call["kind"]["Fun"]]["src"]["TraitImpl"]
    owner = table["trait_impls"][slot["impl_ref"]["id"]]["Ok"]
    params = owner["methods"][slot["item_id"]]["params"]
    yield "bytes_all_eq_star", "destruct", dispatch, params, "trait_clauses", params["trait_clauses"][:-1]

    steps, _, _, _ = load("bytes_any_eq_u8")
    borrow = next(s["Assign"][1]["Ref"] for s in steps
                  if "Assign" in s and s["Assign"][1].get("Ref", {}).get("kind") == "TwoPhaseMut")
    yield "bytes_any_eq_u8", "receiver", loan, borrow, "kind", "Shared"

    _, _, closure, _ = load("bytes_all_lt_u8")
    capture = closure["kind"]["Struct"][0]["ty"]["Untagged"]["Ref"]
    yield ("bytes_all_lt_u8", "capture", "byte iterator needs the matching local FnMut implementation",
           capture, 2, "Mut")

    _, _, _, body = load("bytes_any_eq_char")
    cast = next(s["Assign"][1]["UnaryOp"][0]["Cast"] for s in body
                if "Assign" in s and "UnaryOp" in s["Assign"][1])
    yield "bytes_any_eq_char", "truncate", test, cast["Scalar"]["Integer"], "Unsigned", "U32"

    _, _, _, body = load("bytes_any_ne_zero")
    op = next(s["Assign"][1]["BinaryOp"] for s in body
              if "Assign" in s and "BinaryOp" in s["Assign"][1])
    literal = op[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
    yield "bytes_any_ne_zero", "literal", test, literal, 0, "U32"

    _, _, _, body = load("text_any_digit")
    check = next(s["Call"] for s in body if "Call" in s)
    target = check["call"]["func"]["Regular"]["kind"]["Fun"]
    receiver = functions[target]["signature"]["inputs"][0]["Untagged"]["Ref"]
    yield "text_any_digit", "method", "byte iterator requires a standard ASCII predicate", receiver, 2, "Mut"

    steps, _, _, _ = load("text_any_find_u8")
    view = next(s["Call"] for s in steps if "Call" in s)
    region = view["call"]["func"]["Regular"]["generics"]["regions"][0]
    yield "text_any_find_u8", "view", loan, region, "Body", 4294967295

    name = "bytes_copied_all_lt_u8"
    steps, end, closure, body = load(name)
    _, adapter, _ = [s["Call"] for s in steps if "Call" in s]
    method = adapter["call"]["func"]["Regular"]
    copy = method["generics"]["trait_refs"][1]["skip_binder"]["Untagged"]
    yield name, "copied-copy", dispatch, copy["kind"]["TraitImpl"], "id", 4294967295
    repeated = method["generics"]["trait_refs"][2]["skip_binder"]["Untagged"]
    # Keep the region in range while breaking the connection to the slice.
    region = repeated["trait_decl_ref"]["generics"]["types"][1]["Untagged"]["Ref"][0]
    yield name, "copied-region", dispatch, region, "Body", 0 if region["Body"] else 1
    origin = functions[method["kind"]["Fun"]]["src"]["TraitDefault"]
    owner = table["trait_decls"][origin["trait_ref"]["id"]]["Ok"]
    slot = owner["methods"][origin["item_id"]]
    constraint = slot["params"]["trait_type_constraints"][0]["skip_binder"]["ty"]["Untagged"]["Ref"]
    yield name, "copied-projection", dispatch, constraint, 2, "Mut"
    inherited = slot["skip_binder"]["default"]
    yield name, "copied-default", dispatch, inherited, "id", end["kind"]["Fun"]
    refs = end["generics"]["trait_refs"]
    impl_id = refs[0]["skip_binder"]["Untagged"]["kind"]["TraitImpl"]["id"]
    impl = table["trait_impls"][impl_id]["Ok"]
    ty = impl["impl_trait"]["generics"]["types"]
    yield name, "copied-item", dispatch, ty, 1, ty[0]
    # Change only the outlives tag between Charon schemas, preserving the type and region.
    bound = impl["generics"]["outlives"][0]["skip_binder"]
    tag, = bound[0]
    other = {"Lub": "Llo", "Llo": "Lub"}[tag]
    yield name, "copied-outlives-tag", dispatch, bound, 0, {other: bound[0][tag]}
    slot = functions[end["kind"]["Fun"]]["src"]["TraitDefault"]["item_id"]
    params = impl["methods"][slot]["params"]
    yield name, "copied-binder", dispatch, params, "trait_clauses", params["trait_clauses"][:-1]
    destruct = refs[2]["skip_binder"]["Untagged"]["kind"]["BuiltinOrAuto"]
    yield name, "copied-destruct", dispatch, destruct, "builtin_data", "Trait"
    yield name, "copied-move", loan, adapter["call"]["args"][0]["Move"]["kind"], "Local", 1
    yield name, "copied-cleanup", loan, adapter["on_unwind"]["statements"][0], "kind", {"StorageDead": 0}
    field = closure["kind"]["Struct"][0]["ty"]["Untagged"]["Ref"]
    yield name, "copied-capture", "byte iterator needs the matching local FnMut implementation", field, 2, "Mut"
    read = next(s["Assign"][1]["Use"][0]["Copy"] for s in body
                if "Assign" in s and "Use" in s["Assign"][1] and "Copy" in s["Assign"][1]["Use"][0])
    yield name, "copied-read", test, read[0]["kind"], "Local", 2
    _, call, _, _ = load("bytes_copied_any_eq_star")
    callback = call["generics"]["trait_refs"][1]["skip_binder"]["Untagged"]["trait_decl_ref"]
    _, arg, result = callback["generics"]["types"]
    args = arg["Untagged"]["Adt"]["generics"]["types"]
    yield "bytes_copied_any_eq_star", "copied-tuple", dispatch, args, 0, result

    name = "bytes_sum_usize_copy"
    _, mapping, sum_call = [s["Call"] for s in _statements(functions, name) if "Call" in s]
    mapper = mapping["call"]["func"]["Regular"]
    total = sum_call["call"]["func"]["Regular"]
    method = functions[total["kind"]["Fun"]]["src"]["TraitDefault"]
    iterator, accumulator = (r["skip_binder"]["Untagged"]["kind"]["TraitImpl"]
                             for r in total["generics"]["trait_refs"])
    inherited = table["trait_impls"][iterator["id"]]["Ok"]["methods"][method["item_id"]]
    primitive = table["trait_impls"][accumulator["id"]]["Ok"]["methods"][0]["skip_binder"]
    closure = table["type_decls"][mapper["generics"]["types"][2]["Untagged"]["Adt"]["id"]]["Ok"]
    callback = functions[closure["src"]["Closure"]["info"]["closure_body"]["id"]]
    body = [s["kind"] for s in callback["body"]["Structured"]["body"]["statements"]]
    cast = next(s["Assign"][1]["UnaryOp"][0]["Cast"]["Scalar"]["Integer"]
                for s in body if "Assign" in s and "UnaryOp" in s["Assign"][1])
    yield (name, "sum-overflow", "byte sum requires explicit overflow checks",
           table["runtime_checks"], "overflow_checks", False)
    yield name, "sum-primitive", dispatch, primitive, "id", mapper["kind"]["Fun"]
    yield name, "sum-inherited", dispatch, inherited["skip_binder"], "id", primitive["id"]
    yield name, "sum-instance", dispatch, iterator["generics"]["types"], 0, mapper["generics"]["types"][3]
    yield name, "sum-move", loan, sum_call["call"]["args"][0]["Move"]["kind"], "Local", 3
    yield name, "sum-width", "byte map requires a copy", cast, "Unsigned", "U32"
    yield name, "map-safety", loan, mapping["call"], "safety", "Unsafe"
    yield (name, "map-diagnostic", dispatch, functions[mapper["kind"]["Fun"]]["item_meta"],
           "diagnostic_item", None)

    name = "bytes_collect_u32_deref"
    _, mapping, collect = [s["Call"] for s in _statements(functions, name) if "Call" in s]
    mapper = mapping["call"]["func"]["Regular"]
    end = collect["call"]["func"]["Regular"]
    item = end["generics"]["types"][1]["Untagged"]["Adt"]
    vector = table["type_decls"][item["id"]]["Ok"]
    proof = end["generics"]["trait_refs"][1]["skip_binder"]["Untagged"]
    owner = table["trait_decls"][proof["trait_decl_ref"]["id"]]["Ok"]
    impl = table["trait_impls"][proof["kind"]["TraitImpl"]["id"]]["Ok"]
    target = impl["methods"][0]["skip_binder"]
    method = functions[target["id"]]
    bound = method["generics"]["trait_clauses"][0]["trait_"]["skip_binder"]
    into = table["trait_decls"][bound["id"]]["Ok"]
    closure = table["type_decls"][mapper["generics"]["types"][2]["Untagged"]["Adt"]["id"]]["Ok"]
    callback = functions[closure["src"]["Closure"]["info"]["closure_body"]["id"]]
    body = [s["kind"] for s in callback["body"]["Structured"]["body"]["statements"]]
    cast = next(s["Assign"][1]["UnaryOp"][0]["Cast"]["Scalar"]["Integer"]
                for s in body if "Assign" in s and "UnaryOp" in s["Assign"][1])
    yield name, "collect-vector", dispatch, vector["item_meta"], "diagnostic_item", None
    yield name, "collect-item", dispatch, item["generics"]["types"], 0, mapper["generics"]["types"][3]
    yield name, "collect-slot", dispatch, functions[end["kind"]["Fun"]]["item_meta"], "diagnostic_item", None
    yield name, "collect-trait", dispatch, owner["item_meta"], "diagnostic_item", None
    yield name, "collect-impl", dispatch, target, "id", mapper["kind"]["Fun"]
    yield name, "collect-default", dispatch, method["src"]["TraitImpl"], "reuses_default", True
    yield name, "collect-instance", dispatch, proof["kind"]["TraitImpl"]["generics"], "types", []
    yield name, "collect-into", dispatch, into["implied_clauses"][0]["trait_"]["skip_binder"], "id", bound["id"]
    yield name, "collect-width", "byte map requires a copy", cast, "Unsigned", "U8"
    yield name, "collect-move", loan, collect["call"]["args"][0]["Move"]["kind"], "Local", 3

    name = "bytes_position_first_pair"
    steps, _, closure, body = load(name)
    captures = [s["Assign"][1]["Ref"] for s in steps if "Assign" in s and "Ref" in s["Assign"][1]]
    first, second = [r["place"]["kind"] for r in captures
                     if "Local" in r["place"]["kind"] and r["kind"] == "Shared"]
    yield name, "pair-duplicate", loan, second, "Local", first["Local"]
    env = next(s["Assign"][1]["Aggregate"] for s in steps
               if "Assign" in s and "Aggregate" in s["Assign"][1])
    yield name, "pair-order", loan, env, 1, list(reversed(env[1]))
    fields = closure["kind"]["Struct"]
    lifetime = fields[0]["ty"]["Untagged"]["Ref"][0]
    yield (name, "pair-lifetime", "byte iterator needs the matching local FnMut implementation",
           fields[1]["ty"]["Untagged"]["Ref"], 0, lifetime)
    switch = next(s["Switch"] for s in body if "Switch" in s)
    yield name, "pair-branch", test, switch["data"], "fallback", 1
    missed = switch["branches"][1]["statements"]
    yield name, "pair-shortcut", test, switch["branches"][0], "statements", missed[:1]
    read = missed[5]["kind"]["Assign"][1]["Use"][0]["Copy"][0]
    field = read["kind"]["Projection"][0]["kind"]["Projection"][1]["Field"]
    yield name, "pair-projection", test, field, 1, 0
    equal = missed[6]["kind"]["Assign"][1]["BinaryOp"]
    yield name, "pair-comparison", test, equal, 0, "Ne"
    yield name, "pair-cleanup", test, missed[-2], "kind", {"StorageDead": 0}

    name = "text_rposition_first_pair"
    steps, _, _, _ = load(name)
    view, start, _ = [s["Call"] for s in steps if "Call" in s]
    source = start["call"]["args"][0]["Move"]["kind"]
    yield name, "pair-view", loan, source, "Local", view["dest"]["kind"]["Local"]
    metadata = next(s["Assign"][1]["Ref"]["ptr_metadata"]["Read"] for s in steps
                    if "Assign" in s and "Read" in s["Assign"][1].get("Ref", {}).get("ptr_metadata", {}))
    yield name, "pair-metadata", loan, metadata["kind"]["Projection"][0]["kind"], "Local", 1

    name = "text_position_outside_digits"
    steps, _, _, body = load(name)
    view, start, _ = [s["Call"] for s in steps if "Call" in s]
    region = view["call"]["func"]["Regular"]["generics"]["regions"][0]
    yield name, "scan-view", loan, region, "Body", 4294967295
    source = start["call"]["args"][0]["Move"]["kind"]
    yield name, "scan-source", loan, source, "Local", view["dest"]["kind"]["Local"]
    unwind = view["on_unwind"]["statements"][0]
    yield name, "scan-unwind", loan, unwind, "kind", {"StorageDead": 0}
    low = next(s["Assign"][1]["BinaryOp"] for s in body if "Assign" in s and "BinaryOp" in s["Assign"][1])
    yield name, "scan-low", test, low, 0, "Gt"
    switch = next(s["Switch"] for s in body if "Switch" in s)
    yield name, "scan-branch", test, switch["data"], "fallback", 1
    above, below = (b["statements"] for b in switch["branches"])
    copy = above[2]["kind"]["Assign"][1]["Use"][0]["Copy"]
    yield name, "scan-copy", test, copy[0]["kind"]["Projection"], 1, "PtrMetadata"
    high = above[3]["kind"]["Assign"][1]["BinaryOp"]
    yield name, "scan-high", test, high, 0, "Lt"
    literal = high[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
    yield name, "scan-width", test, literal, 0, "U32"
    yield name, "scan-cleanup", test, above[-1], "kind", {"StorageDead": 6}
    failed = below[-1]["kind"]["Assign"][1]["Use"][0]["Const"]["Untagged"]["kind"]
    yield name, "scan-false", test, failed, "Bool", True
    negate = next(s["Assign"][1]["UnaryOp"] for s in body if "Assign" in s and "UnaryOp" in s["Assign"][1])
    yield name, "scan-negate", test, negate[1]["Move"]["kind"], "Local", 5

    name = "text_rposition_eq_u8"
    steps, _, _, _ = load(name)
    capture = next(s["Assign"][1]["Ref"] for s in steps
                   if "Assign" in s and s["Assign"][1].get("Ref", {}).get("place", {}).get("kind") == {"Local": 2})
    yield name, "scan-needle", loan, capture, "kind", "Mut"

    _, search, _, _ = load("bytes_position_eq_u8")
    decl = functions[search["kind"]["Fun"]]
    edge = decl["src"]["TraitImpl"]
    slot = table["trait_decls"][edge["trait_ref"]["id"]]["Ok"]["methods"][edge["item_id"]]
    payload = decl["signature"]["output"]["Untagged"]["Adt"]
    elem = payload["generics"]["types"][0]["Untagged"]["Scalar"]["Integer"]
    yield "bytes_position_eq_u8", "position-payload", dispatch, elem, "Unsigned", "U32"
    yield ("bytes_position_eq_u8", "position-binder", dispatch,
           slot["params"]["types"][0], "name", "F")
    option = table["type_decls"][payload["id"]]["Ok"]
    yield ("bytes_position_eq_u8", "position-option", dispatch,
           option["kind"]["Enum"][1], "id", 0)

    steps, search, _, _ = load("bytes_position_first_eq_u8")
    refs = [s["Assign"][1]["Ref"] for s in steps if "Assign" in s and "Ref" in s["Assign"][1]]
    borrow, = (r for r in refs if r["kind"] == "Shared" and "Local" in r["place"]["kind"])
    yield "bytes_position_first_eq_u8", "position-source", loan, borrow["place"]["kind"], "Local", 2
    proof = search["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]
    result = proof["trait_decl_ref"]["generics"]["types"]
    yield "bytes_position_first_eq_u8", "position-proof", dispatch, result, 2, result[0]

    steps, _, _, body = load("bytes_position_ne_zero")
    cursor = next(s["Call"] for s in steps if "Call" in s)
    unwind = cursor["on_unwind"]["statements"][0]
    yield "bytes_position_ne_zero", "position-unwind", loan, unwind, "kind", {"StorageDead": 0}
    op = next(s["Assign"][1]["BinaryOp"] for s in body
              if "Assign" in s and "BinaryOp" in s["Assign"][1])
    width = op[2]["Const"]["Untagged"]["kind"]["Integer"]["Unsigned"]
    yield "bytes_position_ne_zero", "position-width", test, width, 0, "U32"

    name = "bytes_rposition_first_eq_u8"
    _, search, _, _ = load(name)
    args = search["generics"]
    owner = functions[search["kind"]["Fun"]]
    edge = owner["src"]["TraitImpl"]
    target = table["trait_impls"][edge["impl_ref"]["id"]]["Ok"]["methods"][edge["item_id"]]
    _, exact, double = (r["skip_binder"]["Untagged"] for r in args["trait_refs"])
    size = table["trait_impls"][exact["kind"]["TraitImpl"]["id"]]["Ok"]
    parent = size["implied_trait_refs"][0]["skip_binder"]["Untagged"]
    traits = llbc_decls(table["trait_decls"])
    back = traits[double["trait_decl_ref"]["id"]]
    next_back = table["trait_impls"][double["kind"]["TraitImpl"]["id"]]["Ok"]["methods"][0]["skip_binder"]
    yield name, "reverse-size", dispatch, args["trait_refs"], 1, args["trait_refs"][2]
    yield name, "reverse-erased", dispatch, args["types"][3]["Untagged"]["Ref"], 0, args["regions"][0]
    yield name, "reverse-supertrait", dispatch, parent["kind"]["TraitImpl"], "id", size["def_id"]
    yield name, "reverse-direction", dispatch, back["item_meta"], "diagnostic_item", None
    yield name, "reverse-binder", dispatch, target["params"]["types"][2], "variance", "Unknown"
    yield name, "reverse-default", dispatch, edge, "reuses_default", True
    yield name, "reverse-next", dispatch, next_back, "id", owner["def_id"]

    filtered = "byte filter requires a byte comparison with an optional checked shift"
    _, _, _, body = load("bytes_count_plain_eq")
    read = next(s["Assign"][1]["Use"][0]["Copy"][0] for s in body
                if "Assign" in s and "Copy" in s["Assign"][1].get("Use", [{}])[0])
    yield "bytes_count_plain_eq", "filter-projection", filtered, read["kind"]["Projection"], 1, "PtrMetadata"

    _, _, _, body = load("bytes_count_shl_u8_ge")
    shift = next(s["Assign"][1]["BinaryOp"] for s in body
                 if "Assign" in s and "BinaryOp" in s["Assign"][1])
    ty = shift[2]["Const"]["Untagged"]["ty"]["Untagged"]["Scalar"]["Integer"]
    yield "bytes_count_shl_u8_ge", "filter-literal", filtered, ty, "Unsigned", "U32"


def verify(root, bundle, env, temp, extract, reject):
    folder = temp / "byte-predicates"
    folder.mkdir()
    tests = dict(_compositions())
    source = folder / "matrix.rs"
    source.write_text("\n".join(tests.values()))
    # Compare both borrowed and copied predicates with the same independent
    # native answers. No second Rust run or duplicated output columns.
    native = [name for name in tests if "_copied_" not in name]
    oracle = TIMINGS.run(
        ["cargo", "run", "--quiet", "--locked", "--offline", "--bin", "byte-predicates", "--", *native],
        env=dict(env, CARGO_TARGET_DIR=str(root / "target/crate-parity")),
        cwd=root / "tools/crate-parity", stdout=subprocess.PIPE, check=True,
    )
    emitter = root / "target/emitter/debug/llbc-emit-js"
    for target, flags in (("host", ()), ("wasm", ("--target=wasm32-unknown-unknown",))):
        llbc = extract(target, bundle, env, folder, source=source, rust_flags=flags)
        output = llbc.with_suffix(".mjs")
        TIMINGS.run([emitter, llbc, output, root / "bindings.json"], cwd=root, check=True)
        data = json.loads(llbc.read_bytes())
        width = data["translated"]["target_information"][0]["value"]["target_pointer_size"]
        if target == "wasm" and width != 4:
            raise ValueError("Expected a 32-bit wasm extraction")
        if target == "host":
            positive = data
        TIMINGS.run(["node", "tools/byte_predicates.mjs", output, str(width), *tests], input=oracle.stdout,
                    cwd=root, check=True, timeout=30)

    # Keep the complete module for both positive comparisons. Restrict only
    # the negative replays to roots they mutate, from the very same source.
    roots = list(dict.fromkeys(name for name, *_ in _mutations(positive)))
    reduced = extract("mutations", bundle, env, folder, source=source, start_from=roots)
    # Confirm each individual root routes without the full matrix's text inputs.
    for name in ("bytes_position_first_eq_u8", "bytes_rposition_first_eq_u8",
                 "bytes_position_first_pair", "text_rposition_first_pair",
                 "bytes_sum_usize_copy", "bytes_collect_u32_deref",
                 "bytes_copied_all_lt_u8", "bytes_copied_any_eq_star",
                 "text_position_outside_digits", "text_rposition_eq_u8"):
        selection = folder / f"only-{name}.json"
        selection.write_text(json.dumps({"export_only": [name]}))
        TIMINGS.run([emitter, reduced, selection.with_suffix(".mjs"), selection], cwd=root, check=True)
    document = json.loads(reduced.read_bytes())
    for name, reason, diagnostic, obj, key, value in _mutations(document):
        for label in _changes([(reason, obj, key, value)]):
            path = folder / f"reject-{label}.llbc"
            path.write_text(json.dumps(document, separators=(",", ":")))
            binding = path.with_suffix(".json")
            binding.write_text(json.dumps({"export_only": [name]}))
            reject(path, diagnostic, binding)
            # Keep a failing witness for diagnosis. Drop successful replays
            # immediately instead of retaining a full LLBC file per mutation.
            path.unlink()
            binding.unlink()
