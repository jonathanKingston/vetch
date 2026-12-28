"""Summarize a single VETCH_AENEAS_FIXTURE_MANIFEST against this checkout.

The certificate runner writes a manifest only after a successful batch.
This summary checks the inventory. It cannot authenticate a file, replay
Lean or combine the results of different runs.
"""
import argparse
import json
from pathlib import Path

import proof_coverage


def summarize(rows, fixtures, default, functions, *, require_full=False):
    """Keep distinct source functions separate from individual export checks."""
    indexes = {f[0]: (f[1], f[4]) for f in fixtures}
    if not isinstance(rows, list) or not rows:
        raise ValueError("expected a nonempty fixture manifest")
    observed = set()
    llbc, aeneas, registry = set(), set(), []
    missing_edits, edits = [], 0
    seen = set()
    for row in rows:
        if not isinstance(row, dict) or row.keys() != {"fixture", "exports", "mutations"}:
            raise ValueError("expected a fixture, its exports and its mutations")
        name, exports, mutations = row["fixture"], row["exports"], row["mutations"]
        if not isinstance(name, str) or name not in indexes or name in seen:
            raise ValueError(f"unknown or repeated fixture {name!r}")
        seen.add(name)
        source, names = indexes[name]
        if not isinstance(exports, list) or not exports or exports != [fn for fn in names if fn in exports]:
            raise ValueError(f"{name} has missing, unknown, repeated or reordered exports")
        if not isinstance(mutations, list):
            raise ValueError(f"{name} has no mutation inventory")
        controls = set()
        for pair in mutations:
            if (not isinstance(pair, list) or len(pair) != 2 or pair[0] not in exports
                    or not isinstance(pair[1], str) or not pair[1].strip() or tuple(pair) in controls):
                raise ValueError(f"{name} has an invalid or duplicate mutation {pair!r}")
            controls.add(tuple(pair))
        edits += len(controls)
        mutated = {fn for fn, _ in controls}
        for fn in exports:
            observed.add((name, fn))
            if fn not in mutated:
                missing_edits.append(f"{name}.{fn}")
            if source is None:
                registry.append(f"{name}.{fn}")
            elif (source, fn) not in functions:
                raise ValueError(f"{source} has no feature function {fn}")
            else:
                (llbc if name in default else aeneas).add((source, fn))

    omitted = [f"{name}.{fn}" for name, (_, exports) in indexes.items() for fn in exports
               if (name, fn) not in observed]
    if require_full and omitted:
        raise ValueError(f"incomplete fixture run, missing {', '.join(omitted)}")
    unique = llbc | aeneas
    return {
        "fixtures": len(rows), "exports": len(observed), "mutations": edits,
        "exports_without_mutations": missing_edits, "omitted_exports": omitted,
        "registry_exports": registry,
        "local": {
            "feature_functions": len(functions), "shared_llbc": len(llbc), "shared_aeneas": len(aeneas),
            "overlap": len(llbc & aeneas), "unique": len(unique),
            "percent": round(proof_coverage.percent(len(unique), len(functions)), 1),
        },
    }


def main():
    from certify_aeneas_units import DEFAULT_GROUPS, selected_fixtures

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--require-full", action="store_true", help="reject any omitted fixture export")
    args = parser.parse_args()
    try:
        rows = json.loads(args.manifest.read_text())
        result = summarize(rows, selected_fixtures(None), DEFAULT_GROUPS, proof_coverage.fixture_functions(),
                           require_full=args.require_full)
    except (ValueError, OSError) as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
