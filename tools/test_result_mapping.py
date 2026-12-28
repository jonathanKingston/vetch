"""Verify that the Lean proof rules out a Result layout that merges Ok and Err."""
from pathlib import Path
import subprocess
import sys
import tempfile
from test_validation import require_rejection


def main():
    proof = Path(sys.argv[1]).read_text()
    mapping = 'def errKey : String := "err"'
    if proof.count(mapping) != 1:
        raise SystemExit("Expected one concrete Err key")

    with tempfile.TemporaryDirectory() as directory:
        mutant = Path(directory) / "BadResult.lean"
        mutant.write_text(proof.replace(mapping, 'def errKey : String := "ok"'))
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", mutant],
            text=True, capture_output=True,
        )
        diagnostic = require_rejection(result, "Err stored under the Ok key")
        if "decide" not in diagnostic:
            raise SystemExit(f"Lean failed to reject Err under the Ok key:\n{result.stdout}\n{result.stderr}")
        print("Lean rejected a Result layout that stores Err under the Ok key.")


if __name__ == "__main__":
    main()
