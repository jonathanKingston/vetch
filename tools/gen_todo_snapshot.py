"""Generate the Rust and Lean/JavaScript snapshot boundary from the app schema."""

import argparse
import json
import re
from pathlib import Path


SOURCE = "Generated from schemas/todo_snapshot.json by tools/gen_todo_snapshot.py."
# Schema primitives use the same wire names as the browser boundary guards.
PRIMITIVES = {
    "u32": ("u32", "U32", "decodeU32"),
    "bool": ("bool", "Bool", "decodeBool"),
    "text": ("String", "String", "decodeText"),
}


def unique_fields(pairs):
    fields = {}
    for name, value in pairs:
        if name in fields:
            raise ValueError(f"duplicate name {name}")
        fields[name] = value
    return fields


def validate_type(ty, known):
    if isinstance(ty, list) and len(ty) == 1:
        validate_type(ty[0], known)
    elif not isinstance(ty, str) or ty not in known:
        raise ValueError(f"expected a primitive, an earlier record, or an array type, got {ty!r}")


def load_schema(path):
    records = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    if not isinstance(records, dict) or "Snapshot" not in records:
        raise ValueError("schema must define a Snapshot record")
    known = set(PRIMITIVES)
    for name, fields in records.items():
        if not re.fullmatch(r"[A-Z][A-Za-z0-9]*", name):
            raise ValueError(f"invalid record name {name!r}")
        if not isinstance(fields, dict) or not fields:
            raise ValueError(f"{name} must define fields")
        for field, ty in fields.items():
            if not re.fullmatch(r"[a-z][a-z0-9]*(?:_[a-z][a-z0-9]*)*", field):
                raise ValueError(f"invalid field name {field!r}")
            validate_type(ty, known)
        known.add(name)
    return records


def rust_type(ty):
    if isinstance(ty, list):
        return f"Vec<{rust_type(ty[0])}>"
    return PRIMITIVES[ty][0] if ty in PRIMITIVES else ty


def lean_type(ty):
    if isinstance(ty, list):
        return f"List ({lean_type(ty[0])})"
    return PRIMITIVES[ty][1] if ty in PRIMITIVES else ty


def lean_decoder(ty):
    if isinstance(ty, list):
        return f"(decodeArray {lean_decoder(ty[0])})"
    return PRIMITIVES[ty][2] if ty in PRIMITIVES else f"decode{ty}"


def lean_field(field):
    first, *rest = field.split("_")
    return first + "".join(word.capitalize() for word in rest)


def contract(ty, records):
    if isinstance(ty, list):
        return f"[{contract(ty[0], records)}]"
    if ty in PRIMITIVES:
        return ty
    fields = ",".join(f"{field}:{contract(inner, records)}" for field, inner in records[ty].items())
    return "{" + fields + "}"


def guard_name(ty):
    return ty if ty in PRIMITIVES else ty[0].lower() + ty[1:]


def guard_steps(fields):
    """Steps of a record guard in BrowserGuards.lean's guard language."""
    keys = ", ".join(json.dumps(field) for field in fields)
    yield f'check [.isRecord [{keys}]] "record"'
    for field, ty in fields.items():
        if isinstance(ty, list):
            if isinstance(ty[0], list):
                raise ValueError(f"nested arrays are not supported in field {field!r}")
            yield f'.check ["{field}"] [.isArray] "array"'
            yield f'.each ["{field}"] (.named "{guard_name(ty[0])}")'
        else:
            yield f'.call (.named "{guard_name(ty)}") ["{field}"]'


def rust_source(records):
    lines = [f"// {SOURCE}"]
    for name, fields in records.items():
        lines.extend(("", f"pub struct {name} {{"))
        lines.extend(f"    pub {field}: {rust_type(ty)}," for field, ty in fields.items())
        lines.append("}")
    return "\n".join(lines) + "\n"


def lean_source(records):
    lines = [
        f"-- {SOURCE}",
        "import BrowserGuards",
        "",
        "namespace BrowserBoundary",
    ]
    for name, fields in records.items():
        lines.extend(("", f"structure {name} where"))
        lines.extend(f"  {lean_field(field)} : {lean_type(ty)}" for field, ty in fields.items())
        lines.extend(("", f"def decode{name} : Wire → Option {name}", "  | .object fields => do"))
        lines.extend(
            f'      let {lean_field(field)} ← fields.lookup "{field}" >>= {lean_decoder(ty)}'
            for field, ty in fields.items()
        )
        lines.extend(("      return { " + ", ".join(map(lean_field, fields)) + " }", "  | _ => none"))
    lines.extend((
        "",
        f'def snapshotContract := "{contract("Snapshot", records)}"',
        "",
    ))
    for name, fields in records.items():
        steps = ",\n  ".join(guard_steps(fields))
        lines.extend((f'def {guard_name(name)}Guard := guardFn "{guard_name(name)}" [', f"  {steps}]", ""))
    names = ", ".join(f"{guard_name(name)}Guard" for name in records)
    lines.extend(("/-- One guard per record, printed by `BrowserBoundary.GuardFn.js`. -/",
                  f"def recordGuards : Table := entries [{names}]"))
    lines.extend(("", "end BrowserBoundary"))
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schema", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    records = load_schema(args.schema)
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "todo_snapshot.rs").write_text(rust_source(records), encoding="utf-8")
    (args.output / "TodoSnapshot.lean").write_text(lean_source(records), encoding="utf-8")


if __name__ == "__main__":
    main()
