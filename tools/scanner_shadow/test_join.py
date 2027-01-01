"""Exercise the join against copies of this attempt's real evidence."""
import json
from pathlib import Path
import shutil
import sys
import tempfile

from scanner_shadow import identity, join


def main(source):
    expected = identity()
    join(source, expected)
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp) / "copy"
        shutil.copytree(source, folder)

        def reject():
            try:
                join(folder, expected)
            except ValueError:
                return
            raise AssertionError("accepted damaged evidence")

        for path in sorted(folder.iterdir()):
            original = path.read_bytes()
            path.unlink()
            reject()
            path.write_bytes(original + b"altered")
            reject()
            path.write_bytes(original)
        extra = folder / "extra"
        extra.touch()
        reject()
        extra.unlink()
        receipt = folder / "receipt.json"
        original = receipt.read_bytes()
        for key in json.loads(original):
            changed = json.loads(original)
            changed[key] = None
            receipt.write_text(json.dumps(changed, sort_keys=True) + "\n")
            reject()
        receipt.write_bytes(original)
        join(folder, expected)
    print("Rejected missing, extra, altered and mismatched evidence.")


if __name__ == "__main__":
    main(Path(sys.argv[1]))
