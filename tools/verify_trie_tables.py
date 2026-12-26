"""Read and challenge the global operands selected by a byte trie LLBC fixture."""


def slots(doc, root):
    """Follow the five actual Global places, including the eager default."""
    block = root["body"]["Structured"]["body"]
    switch, = (s["kind"]["Switch"] for s in block["statements"] if "Switch" in s["kind"])
    steps = [s["kind"] for s in switch["branches"][1]["statements"]]

    def decl(place):
        index = place["kind"]["Global"]["id"]
        item = doc["translated"]["global_decls"][index]["Ok"]
        if item["def_id"] != index or item["ty"] != place["ty"]:
            raise ValueError("byte trie Global place does not match its declaration")
        return item

    trie = decl(steps[8]["Assign"][1]["Ref"]["place"])
    if decl(steps[29]["Assign"][1]["Ref"]["place"]) is not trie:
        raise ValueError("the default must come from the same trie")
    leaf = decl(steps[89]["Assign"][1]["Ref"]["place"])
    width = decl(steps[21]["Assign"][1]["BinaryOp"][2]["Read"])
    base = decl(steps[63]["Assign"][1]["BinaryOp"][1]["Read"])
    fallback = decl(steps[31]["Assign"][1]["Use"][0]["Read"])
    return trie, leaf, width, base, fallback


def initializer(doc, item):
    index = item["value"]["Untagged"]["kind"]["Call"][0]["kind"]["Fun"]
    decl = doc["translated"]["fun_decls"][index]["Ok"]
    if decl["def_id"] != index or decl["src"]["GlobalInitializer"]["id"] != item["def_id"]:
        raise ValueError("byte trie initializer link mismatch")
    return decl


def statements(doc, item):
    return [s["kind"] for s in initializer(doc, item)["body"]["Structured"]["body"]["statements"]]


def unsigned(literal):
    return literal["Untagged"]["kind"]["Integer"]["Unsigned"]


def digits(doc, item):
    return unsigned(statements(doc, item)[1]["Assign"][1]["Use"][0]["Const"])


def payload(doc, item):
    return statements(doc, item)[2]["Assign"][1]["Aggregate"][1]


def edits(doc, root):
    """Only challenge the validator. Never execute a changed dependency."""
    trie, leaf, width, base, fallback = slots(doc, root)
    wrapper = doc["translated"]["type_decls"][trie["ty"]["Untagged"]["Adt"]["id"]]["Ok"]
    row = payload(doc, trie)
    high = max(row, key=lambda p: int(unsigned(p["Const"])[1]))
    # Smallest byte that makes the last index of this window escape the leaf.
    w, b = (int(digits(doc, g)[1]) for g in (width, base))
    length = len(payload(doc, leaf))
    bad = next(k for k in range(256) if b + k * w // 2 + w - 1 >= length)
    shape = statements(doc, leaf)[2]["Assign"][1]["Aggregate"][0]["Array"]
    first = unsigned(row[0]["Const"])
    for name, obj, key, replacement in (
        ("mutable-leaf", leaf["global_kind"]["Static"], "is_mut", True),
        ("thread-local", trie["global_kind"]["Static"], "is_thread_local", True),
        ("unsafe-static", leaf["global_kind"]["Static"], "is_safe", False),
        ("unrelated-init", initializer(doc, leaf)["src"]["GlobalInitializer"], "id", trie["def_id"]),
        ("wrapper", wrapper["kind"]["Struct"][0]["ty"]["Untagged"]["TypeVar"], "Free", 1),
        ("extent", unsigned(shape[1]), 1, str(length - 1)),
        ("byte-encoding", first, 1, "0" + first[1]),
        ("byte-range", first, 1, "256"),
        ("liveness", statements(doc, leaf)[4], "StorageDead", 0),
        ("fallback", digits(doc, fallback), 1, str(len(row))),
        ("zero-width", digits(doc, width), 1, "0"),
        ("base-overflow", digits(doc, base), 1, str(2**32 - 1)),
        ("leaf-bound", unsigned(high["Const"]), 1, str(bad)),
    ):
        yield "table-" + name, obj, key, replacement
