"""Build small synthetic Charon fixtures for the Python validation tests."""


def function_slots(functions):
    slots = []
    for function in functions:
        meta = function["item_meta"]
        name = None
        for elem in meta["name"]:
            name = {"Untagged": {"parent": name, "elem": elem}}
        slots.append({"Ok": {**function, "item_meta": {**meta, "name": name}}})
    return slots
