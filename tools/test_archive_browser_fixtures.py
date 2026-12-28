from pathlib import Path
import re
import tempfile
import unittest

from archive_browser_fixtures import FIXED, RESET, archive_previous


class BrowserFixtureHistoryTests(unittest.TestCase):
    def test_only_fixed_main_build_output_directories_are_listed(self):
        build = Path(__file__).with_name("build.sh").read_text()
        before, after = build.split('check python3 "$2/tools/archive_browser_fixtures.py"')
        self.assertIn("if on_main; then", before.split("fi\n")[-1])
        self.assertIn('check node "$2/tools/aeneas_records.mjs"', after)
        paths = re.findall(r'"\$2/target/browser-fixtures/(aeneas-[a-z0-9-]+)"', build)
        self.assertCountEqual(paths, FIXED)
        self.assertTrue(all(f'/target/browser-fixtures/{name}"' in after for name in FIXED))

    def test_rerun_keeps_complete_and_interrupted_outputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "browser-fixtures"
            root.mkdir()
            untouched = ["aeneas-scanner", "aeneas-unsigned", "todo-shared-llbc", "aeneas-custom"]
            for name in untouched:
                (root / name).mkdir()
            self.assertIsNone(archive_previous(root))
            for name in FIXED | RESET:
                path = root / name
                path.mkdir()
                (path / "report.json").write_bytes(b'{"complete":true}\n')
            previous = archive_previous(root)
            for name in FIXED | RESET:
                self.assertEqual((previous / name / "report.json").read_bytes(), b'{"complete":true}\n')
                (root / name).mkdir()
            interrupted = archive_previous(root)
            self.assertNotEqual(interrupted, previous)
            self.assertTrue((interrupted / "aeneas-owned-literals").is_dir())
            self.assertTrue((previous / "aeneas-owned-literals/report.json").is_file())
            self.assertCountEqual((p.name for p in root.iterdir()), untouched)

    def test_unexpected_file_stops_before_archiving_anything(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "browser-fixtures"
            root.mkdir()
            first, last = min(FIXED), max(FIXED)
            (root / first).mkdir()
            (root / last).write_text("unrelated file")
            with self.assertRaises(ValueError):
                archive_previous(root)
            self.assertTrue((root / first).is_dir())
            self.assertEqual((root / last).read_text(), "unrelated file")


if __name__ == "__main__":
    unittest.main()
