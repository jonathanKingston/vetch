"""Mutation tests for the generic certificate of the compact-control Aeneas scanner.

usage: test_compact_scanner_certificate.py MODULE DRIVER ARTIFACT_MODULE ARTIFACT UNIT MANIFEST

MODULE is the compact-control scanner that build.sh certified. Each edit below
changes what the module computes, or drops a check that the certificate relies
on, and must be refused: by the untrusted driver when the module no longer
parses, otherwise by the kernel refuting the claim that the symbolic executor
reads a tree from the export or that the proved checker relates that tree to
the Aeneas tree. Run with the build's oleans on LEAN_PATH.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from test_counter_validation import PARSE_REJECTION
from test_validation import require_rejection

KERNEL_REJECTION = re.compile(
    r"Tactic `decide` proved that the proposition\s+(Option\.map Tree\.canon \(symExport|AeneasJsCoreCheck\.chkT)"
    r"|\(kernel\) application type mismatch.*?decide\s*\((Option\.map Tree\.canon|AeneasJsCoreCheck\.chkT)"
    # A refuted check stops the elaborator at `kernelOnly` (see AeneasJsCoreCheck.kernelOnly).
    r"|failed to reduce\s+@decide\s*\(AeneasJsCoreCheck\.kernelOnly\s*\(AeneasJsCoreCheck\.chkT", re.S)

# label: (text in the certified module, replacement)
MUTATIONS = {
    "unchecked heading add": ("const $L = $s($F, 1);", "const $L = $F + 1;"),
    "unchecked offset add": ("const $K = $s($G, 1);", "const $K = $G + 1;"),
    "heading marker byte": ("if ($J === 35) {", "if ($J === 36) {"),
    "space byte": ("if (!($J === 32)) {", "if (!($J === 33)) {"),
    "newline phase": ("if ($J === 10) {\n\t\t\t$E = 0;", "if ($J === 10) {\n\t\t\t$E = 1;"),
    "index guard one short": ("$I >= 0xffffffff", "$I >= 0xfffffffe"),
    "loop bound": ("if (!($G < $H)) {", "if (!($G <= $H)) {"),
    "result order": ("return [$E, $F];", "return [$F, $E];"),
    "record fields": ('["phase"]: $f[0]', '["phase"]: $f[1]'),
    "headings guard dropped": ("\t$a($P);\n", ""),
    "byte slice guard dropped": ("$N.length > 0xffffffff", "$N.length > 0xfffffffff"),
}


def main():
    module, driver, artifact_module, artifact, unit, manifest = map(Path, sys.argv[1:7])
    source = module.read_text()
    outcomes = {}
    with tempfile.TemporaryDirectory() as folder:
        for label, (old, new) in MUTATIONS.items():
            assert source.count(old) == 1, f"mutation {label} no longer matches the compact scanner"
            root = Path(folder) / re.sub(r"\W+", "-", label)
            root.mkdir()
            (root / "scanner.mjs").write_text(source.replace(old, new, 1))
            certificate = root / "GenericCompactScanner.lean"
            result = subprocess.run(
                ["lean", "-DwarningAsError=true", "--run", driver, "GenericCompactScanner", certificate,
                 artifact_module, artifact, unit, manifest, "scanner.mjs",
                 "scanner.mjs", root / "scanner.mjs", "scanner.mjs"],
                capture_output=True, text=True, timeout=120)
            if result.returncode != 0:
                require_rejection(result, f"compact mutation {label}", diagnostic=PARSE_REJECTION)
                if certificate.exists():
                    raise AssertionError(f"{label}: rejected module produced a certificate")
                outcomes[label] = "parser"
                continue
            result = subprocess.run(["lean", "-DwarningAsError=true", f"--root={root}", certificate],
                                    capture_output=True, text=True, timeout=600)
            require_rejection(result, f"compact mutation {label} certificate")
            if not KERNEL_REJECTION.search(result.stdout + result.stderr):
                raise AssertionError(f"{label}: certificate failed for a reason other than the checker\n{result.stdout}")
            outcomes[label] = "kernel"
            print(f"  {label}: refused by the kernel", flush=True)
    parsed = sum(1 for how in outcomes.values() if how == "parser")
    print(f"compact scanner: {len(outcomes)} mutations refused ({parsed} by the parser, "
          f"{len(outcomes) - parsed} by the kernel-checked executor and checker).", flush=True)


if __name__ == "__main__":
    main()
