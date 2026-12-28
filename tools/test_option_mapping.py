"""Verify that the Lean proof rules out collapsing Some into None."""
from pathlib import Path
import subprocess
import sys
import tempfile
from test_validation import require_rejection


def main():
    proof = Path(sys.argv[1]).read_text()
    mapping = '  | .some => .object "value"'
    if proof.count(mapping) != 1:
        raise SystemExit("Expected one concrete Some layout")

    with tempfile.TemporaryDirectory() as directory:
        mutant = Path(directory) / "BadOption.lean"
        mutant.write_text(proof.replace(mapping, "  | .some => .null"))
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", mutant],
            text=True, capture_output=True,
        )
        diagnostic = require_rejection(result, "Some-to-None mapping")
        if "rfl" not in diagnostic:
            raise SystemExit(f"Lean failed to reject Some mapped to None:\n{result.stdout}\n{result.stderr}")
        print("Lean rejected routing the LLBC Some variant to JavaScript null.")


if __name__ == "__main__":
    main()
