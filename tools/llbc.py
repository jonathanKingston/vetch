"""Views of Charon 0.1.343's indexed declaration slots and linked names.

Keep the original objects, including their table positions, so a negative
control edits the serialized LLBC that the compiler actually reads.
"""


def llbc_decls(slots):
    return [slot.get("Ok") for slot in slots]


def llbc_path(name):
    parts = []
    while name is not None:
        link = name["Untagged"]
        parts.append(link["elem"])
        name = link["parent"]
    return parts[::-1]
