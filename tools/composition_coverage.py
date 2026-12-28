"""List supplemental syntax checks and local proof registrations without running either."""

import argparse
import json
import re

import proof_coverage
import verify_byte_predicates
from verify_closures_shared import EXPORTS


# Count declarations where written. In particular mutable_vector.rs includes
# mutable_slot.rs and mutable_fields.rs, and vector_loops.rs includes collections.rs.
HOST = ("host",)
BOTH = ("host", "wasm32-unknown-unknown")
SOURCES = {
    "tools/char_loops.rs": ("collections", BOTH),
    "tools/closure_copies.rs": ("shared_closures", HOST),
    "tools/cli_equivalence/mutable_slot.rs": ("shared_vectors", BOTH),
    "tools/cli_equivalence/mutable_fields.rs": ("shared_vectors", BOTH),
    "tools/cli_equivalence/mutable_vector.rs": ("shared_vectors", BOTH),
    "tools/cli_equivalence/vector_loops.rs": ("shared_vectors", BOTH),
}
GENERATOR = "tools/verify_byte_predicates.py"
SCOPE = ("Static inventory only. No Rust, JavaScript or Lean checks ran. "
         "Registry packages and async protocols have separate evidence.")


def inventory():
    llbc, unit = proof_coverage.registered_exports()
    rows = {}
    for source, (case, targets) in SOURCES.items():
        text = (proof_coverage.ROOT / source).read_text()
        names = set(proof_coverage.PUB_FN.findall(text))
        native = names.copy()
        if source == "tools/closure_copies.rs":
            native &= set(EXPORTS["closure_copies"])
        elif source == "tools/char_loops.rs":
            driver = (proof_coverage.ROOT / "tools/collections_native.rs").read_text()
            native &= set(re.findall(r"char_loops::(\w+)\(", driver))
        elif source.endswith("/vector_loops.rs"):
            # Named ("function", function) pairs run through the vector
            # oracle. The separate _verify_plain driver checks the alias.
            native &= {"plain", *re.findall(r'\(\s*"(\w+)"\s*,\s*\1\s*\)', text)}
        rows[source] = {
            "case": case, "native_targets": targets, "native": sorted(native),
            "unselected": sorted(names - native),
            "llbc_registered": sorted(n for n in names if (source, n) in llbc),
            "scalar_unit_registered": sorted(n for n in names if (source, n) in unit),
        }
    # Match the real generator, including its export names. Its temporary
    # matrix.rs is separate from the byte_empty.rs certificate fixture.
    rows[GENERATOR] = {
        "case": "byte_empty", "native_targets": BOTH,
        "native": sorted(dict(verify_byte_predicates._compositions())),
        "unselected": [], "llbc_registered": [], "scalar_unit_registered": [],
    }
    cases = sorted({row["case"] for row in rows.values()})
    for row in rows.values():
        row["count"] = len(row["native"]) + len(row["unselected"])
        row["registered"] = len(set(row["llbc_registered"]) | set(row["scalar_unit_registered"]))
    return {
        "scope": SCOPE,
        "rust_functions": sum(rows[path]["count"] for path in SOURCES),
        "generated_functions": rows[GENERATOR]["count"],
        "registered": sum(row["registered"] for row in rows.values()),
        "sources": rows,
        "command": 'python3 tools/validate.py syntax --aeneas-dir "$AENEAS_DIR"'
                   + "".join(f" --case {case}" for case in cases),
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="include names and per-frontend registrations")
    args = parser.parse_args(argv)
    report = inventory()
    if args.json:
        print(json.dumps(report, indent=2))
        return
    print(report["scope"])
    print("Source  |  Native  |  Unselected  |  Registered  |  Syntax case  |  LLBC targets")
    for source, row in report["sources"].items():
        print(source, len(row["native"]), len(row["unselected"]),
              row["registered"], row["case"], ", ".join(row["native_targets"]), sep="  |  ")
    print(f'{report["rust_functions"]} Rust functions, {report["generated_functions"]} generated cases, '
          f'{report["registered"]} local proof registrations.')
    print(report["command"])


if __name__ == "__main__":
    main()
