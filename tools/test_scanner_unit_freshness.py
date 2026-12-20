"""Synthetic receipt/caller controls. No extraction or native execution is mocked as evidence."""
import hashlib
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import verify

class ScannerReceiptTests(unittest.TestCase):
    def stage(self, mode):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            paths = [root / name for name in ("native", "unit.mjs", "legacy.mjs", "checker", "source.llbc", "manifest.json")]
            for path in paths:
                path.write_text("synthetic " + path.name)
            paths[2].write_text('import * as S from "./scalar.mjs";')
            (root / "unit.d.mts").write_text("declaration")
            (root / "scalar.mjs").write_text("runtime")
            names = ("src/scanner.rs", "tools/scanner_native.rs", "tools/scanner_unit.mjs",
                     "tools/scanner_unit_cases.mjs", "tools/scanner_unit_freshness.mjs",
                     "tools/lean_rejection.mjs", "dist/scalar.mjs", "dist/scalar-add.mjs", "node_modules/typescript/bin/tsc",
                     "target/emitter/debug/scalar-unit-emit", "package-lock.json",
                     "node_modules/typescript/package.json", "node_modules/typescript/lib/tsc.js",
                     "node_modules/typescript/lib/_tsc.js", "node_modules/typescript/lib/lib.d.ts",
                     "node_modules/typescript/lib/lib.dom.d.ts", "node_modules/typescript/lib/lib.es2024.full.d.ts")
            for name in names:
                file = root / name
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text("synthetic " + name)
            (root / "tools/typescript_inputs.mjs").write_bytes(
                (Path(__file__).parent / "typescript_inputs.mjs").read_bytes())
            (root / "node_modules/typescript/package.json").write_text(
                json.dumps({"name": "typescript", "bin": {"tsc": "bin/tsc"}, "version": "5.8.3"}))
            output = root / "output"
            output.mkdir()
            (output / "report.json").write_text('{"complete":true,"requestId":"stale"}')
            def mocked(command):
                if mode == "silent":
                    return
                request_id = command[-1]
                attempt = output / "run-fresh"
                attempt.mkdir()
                bindings = {str(file.absolute()): hashlib.sha256(file.read_bytes()).hexdigest()
                            for file in verify.scanner_unit_inputs(*paths)}
                published = {}
                for name in verify.SCANNER_PUBLISHED:
                    data = ("synthetic " + name).encode()
                    for directory in (output, attempt):
                        (directory / name).write_bytes(data)
                    published[name] = hashlib.sha256(data).hexdigest()
                report = {"complete":mode != "incomplete", "requestId":request_id,
                          "frontend":"aeneas" if mode == "wrong-frontend" else "llbc",
                          "attempt":str(attempt), "bindings":bindings, "publishedFiles":published}
                if mode == "stale":
                    report["requestId"] = "old"
                if mode == "missing-binding":
                    report["bindings"].pop(str(paths[0]))
                if mode == "missing-output":
                    report["publishedFiles"].pop("expected.json")
                if mode == "wrong-attempt":
                    report["attempt"] = str(root / "foreign")
                raw = json.dumps(report)
                for directory in (output, attempt):
                    (directory / "report.json").write_text(raw)
                if mode == "changed-input":
                    paths[1].write_text("changed current module")
                if mode == "changed-runtime":
                    (root / "scalar.mjs").write_text("changed consumed runtime")
                if mode == "changed-typechecker":
                    (root / "node_modules/typescript/lib/_tsc.js").write_text("changed checker")
                if mode.startswith("changed-published:"):
                    (output / mode.split(":",1)[1]).write_text("changed published file")
                if mode == "changed-attempt":
                    (attempt / "expected.json").write_text("changed retained oracle")
                if mode == "changed-receipt":
                    (attempt / "report.json").write_text("different")
            with patch.object(verify,"ROOT",root):
                verify.run_scanner_unit_stage(*paths,output,mocked)

    def test_current_complete_report_is_accepted(self):
        self.stage("good")

    def test_silent_stale_incomplete_or_mutated_reports_refuse(self):
        modes = ["silent", "stale", "incomplete", "wrong-frontend", "missing-binding", "missing-output", "wrong-attempt",
                 "changed-input", "changed-runtime", "changed-typechecker", "changed-attempt", "changed-receipt"]
        modes += ["changed-published:" + name for name in verify.SCANNER_PUBLISHED]
        for mode in modes:
            with self.subTest(mode=mode), self.assertRaises(SystemExit):
                self.stage(mode)

if __name__ == "__main__":
    unittest.main()
