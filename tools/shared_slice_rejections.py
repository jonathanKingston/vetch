"""Challenge the evidence erased by fixed-size, immutable slice iteration."""

from llbc import llbc_decls, llbc_path
import json

from shared_range_rejections import _changes, _check_mutations, _statements


def _slice_mutations(document):
    table = document["translated"]
    functions = llbc_decls(table["fun_decls"])
    direct = _statements(functions, "array_sum")
    numbered = _statements(functions, "weighted")
    into, view, helper = (k["Call"] for k in direct if "Call" in k)
    _, iterator, enumerate_call, _ = (k["Call"] for k in numbered if "Call" in k)
    array = next(k["Assign"][1]["Aggregate"] for k in direct
                 if "Assign" in k and "Aggregate" in k["Assign"][1])
    slice_helper = functions[helper["call"]["func"]["Regular"]["kind"]["Fun"]]
    formal = slice_helper["body"]["Structured"]["locals"]["locals"][1]
    direct_method = functions[into["call"]["func"]["Regular"]["kind"]["Fun"]]
    direct_slot = direct_method["src"]["TraitImpl"]
    declaration = table["type_decls"][iterator["dest"]["ty"]["Untagged"]["Adt"]["id"]]["Ok"]
    loop = next(k["Loop"]["statements"] for k in numbered if "Loop" in k)
    body = [s["kind"] for s in loop]
    _, reborrow = (k["Assign"][1]["Ref"] for k in body
                   if "Assign" in k and "Ref" in k["Assign"][1])
    advance = next(k["Call"] for k in body if "Call" in k)
    match = next(k["Switch"] for k in body if "Switch" in k)
    copies = [k["Assign"][1]["Use"][0]["Copy"] for k in body
              if "Assign" in k and "Use" in k["Assign"][1] and "Copy" in k["Assign"][1]["Use"][0]]
    index, item, deref = copies[:3]
    enumerator = enumerate_call["call"]["func"]["Regular"]
    evidence = enumerator["generics"]["trait_refs"][0]["skip_binder"]["Untagged"]

    yield from _changes((
        ("length", array[0]["Array"][1]["Untagged"]["kind"]["Integer"]["Unsigned"], 1, str(len(array[1])+1)),
        ("into-iterator", direct_slot, "item_id", 1),
        ("view-cleanup", view["on_unwind"]["statements"][0], "kind", "Return"),
        ("private-formal", formal, "ty", deref[0]["ty"]),
        ("public-specialization", slice_helper["item_meta"]["attr_info"], "public", True),
        ("iterator-path", llbc_path(declaration["item_meta"]["name"])[0]["Ident"], 0, "other"),
        ("enumeration", evidence["kind"]["TraitImpl"], "id", direct_slot["impl_ref"]["id"]),
        ("loan", reborrow, "kind", "Shared"),
        ("region", advance["call"]["func"]["Regular"]["generics"]["regions"], 0, {"Body": 10000}),
        ("option", match["data"]["branches"][0], 1, 1),
        ("index", index[0]["kind"]["Projection"][1]["Field"], 1, 1),
        ("item-evidence", item, 1, index[1]),
        ("deref", deref[0]["kind"]["Projection"], 1, {"Field": [None, 0]}),
    ))

    # Extra reads of the original iterator prevent replacing it with a cursor.
    loop.insert(body.index({"Switch": match}) + 1, {"kind": {"PlaceMention": advance["dest"]}})
    yield "extra-use"


def verify_shared_slices(root, env, temp):
    """Reuse verify_iterators' LLBC extraction and its successful execution check."""
    folder = temp / "shared-slices"
    folder.mkdir()
    bindings = folder / "bindings.json"
    bindings.write_text(json.dumps({"export_only": ["array_sum", "weighted", "first_index_of"]}))
    _check_mutations(root, env, folder, temp / "iterators.llbc", bindings, _slice_mutations,
                     kind="slice", diagnostic="unsupported immutable array or slice iteration")
