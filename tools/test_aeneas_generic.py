"""Mutation tests for the generic Aeneas certificate driver.

usage: test_aeneas_generic.py DIST DRIVER ARTIFACT UNIT MANIFEST

Runs proof/ValidateAeneasJsMain.lean on mutated copies of counter-aeneas.mjs
(the same edits as the counter-specific suite) and requires every one to be
refused: by the untrusted driver when the module does not parse, otherwise by
Lean's kernel refuting the certificate's claim that the symbolic executor
reads a tree from the export, or that the proved checker relates that tree to
the Aeneas tree. The unit JSON only selects exports:
every claim is about the artifact's own tree, which the artifact ties to the
JSON and to the Rust function. Run with the build's oleans on LEAN_PATH.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from test_counter_validation import BUILDS, PARSE_REJECTION
from test_validation import require_rejection

MODULE = "counter-aeneas.mjs"
KERNEL_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+(Option\.map Tree\.canon \(symExport|AeneasJsCoreCheck\.chkT)"
    r"|\(kernel\) application type mismatch.*?decide\s*\((Option\.map Tree\.canon|AeneasJsCoreCheck\.chkT)"
    # A refuted check stops the elaborator at `kernelOnly` (see AeneasJsCoreCheck.kernelOnly).
    r"|failed to reduce\s+@decide\s*\(AeneasJsCoreCheck\.kernelOnly\s*\(AeneasJsCoreCheck\.chkT", re.S)


def main():
    dist, driver, artifact, unit, manifest = map(Path, sys.argv[1:6])
    source = (dist / MODULE).read_text()
    mutations = {}
    for label, (_, old, new) in BUILDS["aeneas"]["changes"].items():
        assert old in source, f"mutation {label} no longer matches {MODULE}"
        mutations[label] = source.replace(old, new, 1)
    mutations["trailing"] = source + "globalThis.bad = 1;\n"
    mutations["duplicate"] = source + source

    outcomes = {}
    with tempfile.TemporaryDirectory() as folder:
        for label, text in mutations.items():
            root = Path(folder) / label
            (root / "dist").mkdir(parents=True)
            (root / "proof" / "generated").mkdir(parents=True)
            (root / "dist" / MODULE).write_text(text)
            certificate = root / "proof" / "generated" / "GenericAeneasCounter.lean"
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "--run", driver, "GenericAeneasCounter", certificate,
                 "AeneasScalarArtifact", artifact, unit, manifest, MODULE,
                 MODULE, root / "dist" / MODULE, f"../../dist/{MODULE}"],
                capture_output=True, text=True, timeout=90)
            if result.returncode != 0:
                require_rejection(result, f"generic mutation {label}", diagnostic=PARSE_REJECTION)
                if certificate.exists():
                    raise AssertionError(f"{label}: rejected module produced a certificate")
                outcomes[label] = "parser"
                continue
            if "certified: 2 " not in result.stdout:
                raise AssertionError(f"{label}: the driver did not select both exports\n{result.stdout}")
            result = subprocess.run(["lean", "-DwarningAsError=true", f"--root={certificate.parent}", certificate],
                                    capture_output=True, text=True, timeout=600)
            require_rejection(result, f"generic mutation {label} certificate")
            if not KERNEL_REJECTION.search(result.stdout + result.stderr):
                raise AssertionError(f"{label}: certificate failed for a reason other than the executor\n{result.stdout}")
            outcomes[label] = "kernel"
    parsed = sum(1 for how in outcomes.values() if how == "parser")
    print(f"generic aeneas: {len(outcomes)} mutations rejected ({parsed} by the parser, "
          f"{len(outcomes) - parsed} by the kernel-checked executor and checker).", flush=True)


if __name__ == "__main__":
    main()
