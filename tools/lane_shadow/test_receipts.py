"""Exercise the join on copies of the evidence only. No builds are modified."""
import json
from pathlib import Path
import shutil
import sys
import tempfile

from lanes import canonical, info, join, receipt, require


def test(lane, source):
    expected = info(lane)
    body = receipt(source, expected)
    require((source / "receipt.json").read_bytes() == body, "invalid original")
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp).resolve()
        for relative in json.loads(body)["evidence"]:
            dest = folder / relative
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source / relative, dest)
        require(receipt(folder, expected) == body, "copy drift")
        def reject():
            try:
                join(folder, expected)
            except (ValueError, FileNotFoundError):
                return
            raise AssertionError("accepted incorrect evidence")

        proof = folder / "receipt.json"
        reject()
        for key in json.loads(body):
            stale = json.loads(body)
            stale[key] = None
            proof.write_bytes(canonical(stale))
            reject()
        proof.write_bytes(body)
        if lane == "todo":
            files = ["proof/report.json", "proof/public-declarations.stdout", "browser/dist/todo-dom.mjs",
                     "original-todo/todo-dom.llbc", "browser/chromium/abi/result.json",
                     "original-llbc/chromium/ordinary/result.json", "functional-app/storage.log",
                     "functional-named/receipt.json", "revised-aeneas/checked/roles.json",
                     "revised-aeneas/checked/schedule.json", "revised-llbc/dist/todo-dom.mjs",
                     "revised-aeneas/dist/todo-dom.d.mts", "revised-aeneas/chromium/differential/result.json",
                     "revised-llbc/chromium/differential/result.json"]
        else:
            files = ["cli/equivalence/report.json", "cli/package-proof/report.json", "cli/audit/report.json",
                     "compact/scanner-aeneas.mjs", "cli/chromium/revised/result.json"]
        for name in files:
            item = folder / name
            data = item.read_bytes()
            for damaged in (None, data + b"x"):
                if damaged is None:
                    item.unlink()
                else:
                    item.write_bytes(damaged)
                reject()
            item.write_bytes(data)
        join(folder, expected)
    print(lane, "passed identity, deletion and corruption controls")


if __name__ == "__main__":
    test(sys.argv[1], Path(sys.argv[2]).resolve())
