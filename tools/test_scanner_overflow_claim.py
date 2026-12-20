"""The generic scanner certificate claims that heading-count overflow throws.

usage: test_scanner_overflow_claim.py DIST DRIVER ARTIFACT_MODULE ARTIFACT UNIT MANIFEST

Replaces the checked `$add(headings, 1)` in the shipped scanner with a plain
`headings += 1` (and drops the then unused import). Nothing bounds `headings`,
so by default the proved checker must refuse it (the kernel refutes `_checks`).
With `--lax` the same module is accepted, and its certificate then claims
nothing about overflow: the default is what makes the overflow claim. Run with
the build's oleans on LEAN_PATH.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from test_validation import require_rejection

CHECKS_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+AeneasJsCoreCheck\.chkT"
    r"|\(kernel\) application type mismatch.*?decide\s*\(AeneasJsCoreCheck\.chkT"
    # A refuted check stops the elaborator at `kernelOnly` (see AeneasJsCoreCheck.kernelOnly).
    r"|failed to reduce\s+@decide\s*\(AeneasJsCoreCheck\.kernelOnly\s*\(AeneasJsCoreCheck\.chkT", re.S)
CHECKED = "headings = ($add(headings, 1));"


def main():
    dist, driver, module, artifact, unit, manifest = map(Path, sys.argv[1:7])
    source = (dist / "scanner.mjs").read_text()
    assert CHECKED in source, "the scanner no longer adds headings with $add"
    mutated = source.replace(CHECKED, "headings += 1;", 1)
    mutated = "\n".join(line for line in mutated.split("\n") if not line.startswith("import "))
    with tempfile.TemporaryDirectory() as folder:
        root = Path(folder)
        (root / "scanner.mjs").write_text(mutated)
        for lax in ([], ["--lax"]):
            certificate = root / ("Lax.lean" if lax else "Strict.lean")
            subprocess.run(["lean", "-DwarningAsError=true", "--run", driver, *lax, "GenericAeneasScanner",
                            certificate, module, artifact, unit, manifest, "scanner.mjs",
                            "scanner.mjs", root / "scanner.mjs", str(root / "scanner.mjs")],
                           check=True, capture_output=True, text=True, timeout=120)
            result = subprocess.run(["lean", "-DwarningAsError=true", certificate],
                                    capture_output=True, text=True, timeout=600)
            if lax:
                if result.returncode != 0:
                    raise AssertionError(f"--lax certificate failed\n{result.stdout}\n{result.stderr}")
            else:
                require_rejection(result, "unchecked heading add")
                if not CHECKS_REJECTION.search(result.stdout + result.stderr):
                    raise AssertionError(f"unchecked heading add failed for another reason\n{result.stdout}")
    print("scanner overflow claim: an unchecked heading add is refused, and accepted only with --lax.", flush=True)


if __name__ == "__main__":
    main()
