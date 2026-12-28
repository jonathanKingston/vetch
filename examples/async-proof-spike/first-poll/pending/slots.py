"""Select the initialized child and its last-use loan in the two inlined polls."""
from collections import Counter
from copy import deepcopy
import json

from validate_async_llbc import (
    U32, UNIT, checked_method, declaration, declarations, nominal, path, require, values,
)

F0, F1 = {"Field": [None, 0]}, {"Field": [None, 1]}
BOOL = {"Untagged": {"Scalar": "Bool"}}


def effects(block):
    # Local lifetime markers are still covered by the complete input hash.
    return [s["kind"] for s in block["statements"]
            if "StorageLive" not in s["kind"] and "StorageDead" not in s["kind"]]


def peel(place, *projections):
    for expected in projections:
        place, actual = place["kind"]["Projection"]
        require(actual == expected, "wrong field or dereference")
    return place


def arms(stmt, cases, default):
    switch = stmt["Switch"]
    data = switch["data"]
    labels = [(c["Untagged"]["kind"], i) for c, i in data["branches"]]
    require(labels == cases and data["fallback"] == default, "unexpected dispatch")
    return data["scrutinee"], switch["branches"]


def branch(stmt, test, move=False):
    scrutinee, blocks = arms(stmt, [({"Bool": False}, 1)], 0)
    operand = scrutinee["Value"]
    require((operand["Move"] if move else operand["Copy"][0]) == test, "wrong branch value")
    return blocks


def driver(table):
    fn, = [f for f in table["fun_decls"] if f and path(f) == ("subject", "drive")]
    return fn["body"]["Structured"]


def local(variable):
    return {"kind": {"Local": variable["index"]}, "ty": variable["ty"]}


def typed(table, ty, name):
    item = declaration(table, "Type", ty["Untagged"]["Adt"]["id"])
    require(path(item) == name, "unexpected type")
    return item


def check_drops(table, fresh, owner, before, once, twice):
    def destructor(stmt, place, types):
        drop = stmt["Drop"]
        ptr = drop["fn_ptr"]
        fn = declaration(table, "Fun", ptr["kind"]["Fun"])
        self_ty, = checked_method(table, fn, ("core", "marker", "Destruct"), "Builtin")
        require(drop["place"] == place and drop["kind"] == "Precise"
                and ptr["generics"]["types"] == types
                and nominal(table, self_ty) == nominal(table, place["ty"])
                and effects(drop["on_unwind"]) == ["UnwindResume"], "wrong drop target")
        return fn

    def body(fn):
        code = fn["body"]["Structured"]
        result, receiver, *_ = code["locals"]["locals"]
        first, unit, last = effects(code["body"])
        ctor = {"Aggregate": [{"Adt": [UNIT["Untagged"]["Adt"], None, None]}, []]}
        require(code["locals"]["arg_count"] == 1 and result["ty"] == UNIT
                and unit == {"Assign": [local(result), ctor]}, "unexpected destructor body")
        return local(receiver), first, last

    frame = destructor(before, fresh, [])
    pin = destructor(once, owner, [fresh["ty"]])
    require(pin is destructor(twice, owner, [fresh["ty"]]), "inconsistent owner drop")
    receiver, forward, ret = body(pin)
    drop = forward["Drop"]
    trait, method = drop["fn_ptr"]["kind"]["Trait"]
    require(ret == "Return" and drop["kind"] == "Precise" and method == 0
            and peel(drop["place"], F0, "Deref") == receiver
            and trait["Untagged"]["kind"]["BuiltinOrAuto"]["builtin_data"] == "UntrackedDestruct"
            and path(declaration(table, "TraitDecl", trait["Untagged"]["trait_decl_ref"]["id"]))
            == ("core", "marker", "Destruct")
            and effects(drop["on_unwind"]) == ["UnwindResume"], "wrong forwarded drop")
    receiver, tag, dispatch = body(frame)
    cases = [({"Integer": {"Unsigned": ["U32", n]}}, i) for i, n in enumerate(("0", "3"))]
    test, blocks = arms(dispatch, cases, 2)
    dest, read = tag["Assign"]
    require(peel(read["Discriminant"], "Deref") == receiver
            and test == {"Value": {"Move": dest}}
            and [effects(b) for b in blocks] == [["Return"]] * 3, "unexpected frame cleanup")


def rewrite(doc):
    """Check both sites and the three drops before editing either inlined poll."""
    table = declarations(doc)
    code = driver(table)
    uses = Counter(values(code["body"], "Local"))

    def formal(name):
        var, = [v for v in code["locals"]["locals"] if v["name"] == name]
        return local(var)

    init, start, ret = effects(code["body"])
    fresh, ctor = init["Assign"]
    adt, tag, _ = ctor["Aggregate"][0]["Adt"]
    capture, = ctor["Aggregate"][1]
    begin, cancel = branch(start, formal("start"))
    move, own, loan, *first, resume = effects(begin)
    again, stop = branch(resume, formal("resume"))
    *second, _, twice, done = effects(again)
    _, once = effects(stop)
    _, before = effects(cancel)
    tmp, use = move["Assign"]
    owner, wrapper = own["Assign"]
    ref, borrow = loan["Assign"]
    require(ret == done == "Return" and tag == 0 and adt == fresh["ty"]["Untagged"]["Adt"]
            and capture["Copy"][0] == formal("x") and use["Use"][0] == {"Move": fresh}
            and nominal(table, owner["ty"]) == ("core", "pin", "PinMacroHelper")
            and owner["ty"]["Untagged"]["Adt"]["generics"]["types"] == [fresh["ty"]]
            and wrapper["Aggregate"][1] == [{"Move": tmp}]
            and ref["ty"]["Untagged"]["Ref"][1:] == [fresh["ty"], "Mut"]
            and borrow["Ref"]["kind"] == "Mut" and peel(borrow["Ref"]["place"], F0) == owner,
            "wrong frame construction or owner")
    check_drops(table, fresh, owner, before, once, twice)

    slot, child_ty = check_layout(table, fresh)

    def poll(steps):
        dispatch, loan, wrap, read, select = steps
        cases = [({"Discriminant": [adt, i]}, i) for i in range(4)]
        test, (initial, _, _, waiting) = arms(dispatch, cases, None)
        dest = test["Discriminant"]
        load, make, store = effects(initial)
        value, source = load["Assign"]
        tmp, construct = make["Assign"]
        flag, word = construct["Aggregate"][1]
        field, use = store["Assign"]
        manual = peel(field, F0)
        active = peel(manual, F1)
        require(peel(dest, "Deref") == ref and not effects(waiting)
                and peel(source["Use"][0]["Copy"][0], {"Field": [0, 0]}) == dest
                and flag["Const"]["Untagged"]["kind"] == {"Bool": False} and word["Copy"][0] == value
                and construct["Aggregate"][0]["Adt"] == [child_ty["Untagged"]["Adt"], None, None]
                and use["Use"][0] == {"Read": tmp} and tmp["ty"] == field["ty"] == child_ty
                and nominal(table, manual["ty"]) == ("core", "mem", "manually_drop", "ManuallyDrop")
                and manual["ty"]["Untagged"]["Adt"]["generics"]["types"] == [child_ty]
                and active["ty"] == slot["ty"] and peel(active, {"Field": [3, 1]}) == dest,
                "wrong child store or resume")
        unique, borrow = loan["Assign"]
        pin, ctor_pin = wrap["Assign"]
        pointer, = ctor_pin["Aggregate"][1]
        polled, get = read["Assign"]
        place = get["Use"][0]["Copy"][0]
        require(borrow["Ref"]["kind"] == "Mut" and borrow["Ref"]["place"] == field
                and unique["ty"]["Untagged"]["Ref"][1:] == [child_ty, "Mut"]
                and pointer == {"Read": unique} and peel(place, F0, "Deref", F0) == pin,
                "wrong child loan or flag read")
        ready, pending = branch(select, polled, move=True)
        value, ready_poll, payload, add, result, returned = effects(ready)
        require("Aggregate" in ready_poll["Assign"][1] and "Use" in payload["Assign"][1]
                and add["Assign"][1]["BinaryOp"][0] == {"Add": "Wrap"}
                and peel(value["Assign"][1]["Use"][0]["Copy"][0], F1, "Deref", F0) == pin,
                "wrong Ready payload")
        raw, cast, write, empty, suspended = effects(pending)
        addr, address = raw["Assign"]
        helper, convert = cast["Assign"]
        op, arg = convert["UnaryOp"]
        target, update = write["Assign"]
        marked = update["Use"][0]["Const"]["Untagged"]["kind"]
        require(address["RawPtr"]["place"] == pin and address["RawPtr"]["kind"] == "Mut"
                and arg["Copy"][0] == addr and peel(target, F0, "Deref", F0, "Deref") == helper
                and target["ty"] == place["ty"] == BOOL and marked == {"Bool": True}
                and all(uses[p["kind"]["Local"]] == 2 for p in (tmp, unique, addr, helper))
                # The Pin is defined, read twice and addressed once.
                and uses[pin["kind"]["Local"]] == 4,
                "wrong flag write or additional use")
        check_pin(table, child_ty, pin, addr, helper, op["Cast"]["RawPtr"])
        require(result["Assign"][0] == empty["Assign"][0]
                and nominal(table, result["Assign"][0]["ty"]) == ("core", "task", "poll", "Poll")
                and result["Assign"][1]["Aggregate"][0]["Adt"][1] == 0
                and empty["Assign"][1]["Aggregate"][0]["Adt"][1] == 1
                and returned["SetDiscriminant"] == [dest, 1]
                and suspended["SetDiscriminant"] == [dest, 3], "wrong poll result or tag")

        def apply():
            # Keep the original tag-3 write. Construct a typed active variant
            # before borrowing the child. The memory interpretation is conditional.
            saved = deepcopy(ctor)
            saved["Aggregate"][0]["Adt"][1] = suspended["SetDiscriminant"][1]
            saved["Aggregate"][1].append(use["Use"][0])
            store["Assign"] = [dest, saved]
            final = deepcopy(ctor)
            final["Aggregate"][0]["Adt"][1] = returned.pop("SetDiscriminant")[1]
            returned["Assign"] = [dest, final]
            borrow["Ref"]["place"]["kind"] = active["kind"]
            pointer["Move"] = pointer.pop("Read")
            arm = pending["statements"]
            arm[:] = [s for s in arm if s["kind"] is not raw and s["kind"] is not cast]
            write["Assign"][0] = deepcopy(place)
            return marked

        return apply

    enter, continue_poll = poll(first), poll(second)
    slot["ty"] = child_ty
    control = enter()
    continue_poll()
    return control


def check_layout(table, fresh):
    frame = typed(table, fresh["ty"], ("subject", "original", "with_pending", "<builtin>"))
    variants = frame["kind"]["Enum"]
    require([v["name"] for v in variants] == ["Unresumed", "Returned", "Panicked", "Suspend0"]
            and all(v["fields"][0]["ty"] == U32 for v in variants), "wrong frame variants")
    slot = variants[3]["fields"][1]
    child_ty, = slot["ty"]["Untagged"]["Adt"]["generics"]["types"]
    child = typed(table, child_ty, ("subject", "original", "PendingOnce"))
    require([(f["name"], f["ty"]) for f in child["kind"]["Struct"]] == [("polled", BOOL), ("value", U32)]
            and nominal(table, slot["ty"]) == ("core", "mem", "maybe_uninit", "MaybeUninit"),
            "unexpected child or slot")

    def layout(item, size):
        data = item["layout"][0]["value"]
        chosen = data["size"]["chosen"]["Untagged"]["Constant"]["Untagged"]
        require(chosen["kind"]["Integer"]["Unsigned"] == ["Usize", str(size)], "wrong frame or child size")
        return data["variant_layouts"]

    variants = layout(frame, 16)
    offsets = [[field["chosen"] for field in row["field_offsets"]] for row in variants]
    tags = [row["tagger"] for row in variants]
    fields = layout(child, 8)[0]["field_offsets"]
    require(offsets == [[0], [0], [0], [0, 4]]
            and tags == [[[12, {"Unsigned": ["U8", str(i)]}]] for i in range(4)]
            and [f["chosen"] for f in fields] == [4, 0], "unexpected frame or child layout")
    return slot, child_ty


def check_pin(table, child_ty, pin, addr, helper, cast):
    def wrapper(ty, name):
        adt = ty["Untagged"]["Adt"]
        item = typed(table, ty, name)
        arg, = adt["generics"]["types"]
        require(item["layout"][0]["value"]["repr"]["transparent"] is True
                and arg["Untagged"]["Ref"][1:] == [child_ty, "Mut"], "wrong Pin wrapper")

    wrapper(pin["ty"], ("core", "pin", "Pin"))
    for ty, name in ((addr["ty"], ("Pin",)), (helper["ty"], ("helper", "PinHelper")),
                     (cast, ("helper", "PinHelper"))):
        base, kind = ty["Untagged"]["RawPtr"]
        require(kind == "Mut", "wrong raw pointer kind")
        wrapper(base, ("core", "pin", *name))


def check_wrappers(raw, witness):
    """Only the two generic wrapper definitions may differ from the reviewed input."""
    table = declarations(witness)
    name = ("core", "mem", "maybe_uninit", "MaybeUninit")
    union, = [t for t in table["type_decls"] if t and path(t) == name]
    empty, value = union["kind"]["Union"]
    wrapper = value["ty"]["Untagged"]["Adt"]
    manual = declaration(table, "Type", wrapper["id"])
    inner, = manual["kind"]["Struct"]
    param = {"Untagged": {"TypeVar": {"Free": 0}}}
    require(empty["name"] == "uninit" and empty["ty"] == UNIT
            and path(manual) == ("core", "mem", "manually_drop", "ManuallyDrop")
            and value["name"] == inner["name"] == "value"
            and wrapper["generics"]["types"] == [param] and inner["ty"] == param,
            "unexpected wrapper fields")
    for item, fields in ((union, [UNIT, value["ty"]]), (manual, [param])):
        layout, = item["layout"]
        data = layout["value"]
        require(item["item_meta"]["opacity"] == "Transparent" and data["repr"]["transparent"] is True
                and layout["key"] == "x86_64-unknown-linux-gnu", "unexpected wrapper layout")
        for key, op in (("size", "SizeOf"), ("align", "AlignOf")):
            bound = data[key]["guarantee"]
            terms = bound["Untagged"]["Max"] if item is union else [bound]
            types = [t["Untagged"]["Constant"]["Untagged"]["kind"][op] for t in terms]
            require(types == fields, "unexpected wrapper size or alignment")
        # Re-hide only the two declarations in this independent copy.
        item["item_meta"]["opacity"], item["kind"], item["layout"] = "Foreign", "Opaque", []
    require(json.dumps(witness, ensure_ascii=False, separators=(",", ":")).encode() == raw,
            "wrapper extraction changed unrelated LLBC")
