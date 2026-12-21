"""Semantic controls below the independent raw and derivative digest gates."""
import json

from validate_async_llbc import declaration, declarations, require, values
from .slots import driver, effects, rewrite


def check_selector(raw, model, statements):
    # A bijection of statement IDs must commute with the rewrite. Only the
    # in-memory selector sees this input. The extractor hash stays mandatory.
    def renumber(data):
        doc = json.loads(data)
        for index, stmt in statements(doc):
            stmt["id"] = index + 10000
        return doc

    changed = renumber(raw)
    rewrite(changed)
    require(changed == renumber(model), "pending rewrite depends on statement IDs")

    doc = json.loads(raw)
    table = declarations(doc)
    code = driver(table)["body"]

    def reject(node, key, bad, reason):
        old, node[key] = node[key], bad
        before = json.dumps(doc)
        try:
            rewrite(doc)
        except ValueError as error:
            require(str(error) == reason, f"unexpected selector rejection: {error}")
        else:
            raise ValueError(f"accepted {reason}")
        require(json.dumps(doc) == before, "partial rewrite before rejection")
        node[key] = old

    # In each case exercise the second poll or its cleanup where possible.
    stores = [p for p, rhs in values(code, "Assign") if "Read" in rhs.get("Use", [{}])[0]]
    reject(stores[-1]["kind"]["Projection"], 1, {"Field": [None, 1]}, "wrong field or dereference")
    borrows = [r for r in values(code, "Ref") if isinstance(r, dict) and "place" in r]
    reject(borrows[-1], "kind", "Shared", "wrong child loan or flag read")
    # Introduce a second read of the loan in the sibling Ready arm. This
    # also checks that the use counter traverses both branches.
    loans = [dst for dst, rhs in values(code, "Assign") if "Ref" in rhs]
    copies = [rhs["Use"] for _, rhs in values(code, "Assign") if "Copy" in rhs.get("Use", [{}])[0]]
    reject(copies[-1], 0, {"Read": loans[-1]}, "wrong flag write or additional use")
    addresses = [r for r in values(code, "RawPtr") if isinstance(r, dict) and "place" in r]
    reject(addresses[-1], "kind", "Const", "wrong flag write or additional use")
    reject(list(values(code, "SetDiscriminant"))[-1], 1, 1, "wrong poll result or tag")
    after, _, before = values(code, "Drop")
    reject(after["fn_ptr"], "kind", before["fn_ptr"]["kind"], "wrong drop target")
    frame = declaration(table, "Fun", before["fn_ptr"]["kind"]["Fun"])
    _, unit, _ = effects(frame["body"]["Structured"]["body"])
    reject(unit["Assign"][1]["Aggregate"], 1, [{"Move": loans[-1]}], "unexpected destructor body")
