"""Verify that the Lean proof rules out an enum tag key a variant field could reuse."""
from pathlib import Path
import subprocess
import sys
import tempfile
from test_validation import require_rejection


def main():
    proof = Path(sys.argv[1]).read_text()
    mapping = 'def tagKey : String := "$tag"'
    if proof.count(mapping) != 1:
        raise SystemExit("Expected one concrete enum tag key")

    with tempfile.TemporaryDirectory() as directory:
        mutant = Path(directory) / "BadEnum.lean"
        # `_tag` is a Rust identifier, so a variant field could share the key.
        mutant.write_text(proof.replace(mapping, 'def tagKey : String := "_tag"'))
        result = subprocess.run(
            ["lean", "-DwarningAsError=true", mutant],
            text=True, capture_output=True,
        )
        diagnostic = require_rejection(result, "field-like enum tag key")
        if "decide" not in diagnostic:
            raise SystemExit(f"Lean failed to reject a field-like tag key:\n{result.stdout}\n{result.stderr}")
        print("Lean rejected an enum tag key that a Rust field name could reuse.")


if __name__ == "__main__":
    main()
