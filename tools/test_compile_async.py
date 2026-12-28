"""No compiler jobs needed to test concurrent async artifact publication."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import tempfile
import threading
import unittest
from unittest.mock import patch

import compile_async


class PublicationTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.output = self.root / "api.mjs"

    def stage(self, name, root=None):
        module = (root or self.root) / name / self.output.name
        module.parent.mkdir()
        for suffix in compile_async.OUTPUTS:
            path = module.with_suffix(suffix)
            if suffix == ".certified":
                (path / "work").mkdir(parents=True)
                for file in ["report.json", "work/Proof.lean", ".vetch-manifest.json"]:
                    (path / file).write_text(name)
            else:
                path.write_text(name)
        return module

    def test_complete_proof_tree_survives_stage_cleanup(self):
        def files(root):
            return {p.relative_to(root): p.read_bytes() for p in root.rglob("*") if p.is_file()}

        with tempfile.TemporaryDirectory(dir=self.root) as folder:
            module = self.stage("build", root=Path(folder))
            expected = files(module.parent)
            compile_async.publish(module, self.output, True, True)
        self.assertEqual(files(self.root), expected)

    def test_existing_output_including_unused_sidecar_is_refused(self):
        module = self.stage("compile")
        for suffix in compile_async.OUTPUTS:
            path = self.output.with_suffix(suffix)
            with self.subTest(suffix=suffix):
                path.write_text("keep")
                with self.assertRaisesRegex(ValueError, "already exists"):
                    compile_async.publish(module, self.output, False, None)
                self.assertEqual(path.read_text(), "keep")
                path.unlink()

    def test_existing_symlinks_and_late_conflict_are_preserved(self):
        module = self.stage("compile")
        other = self.root / "other"
        for suffix in [".certified", ".mjs"]:
            path = self.output.with_suffix(suffix)
            path.symlink_to(other)
            with self.assertRaisesRegex(ValueError, "already exists"):
                compile_async.publish(module, self.output, True, True)
            self.assertEqual(path.readlink(), other)
            path.unlink()
        other.write_text("keep")
        check = compile_async.check_paths

        def conflict(output):
            check(output)
            output.symlink_to(other)

        with patch.object(compile_async, "check_paths", conflict), self.assertRaises(FileExistsError):
            compile_async.publish(module, self.output, True, True)
        self.assertEqual(self.output.readlink(), other)
        self.assertEqual(other.read_text(), "keep")
        self.assertEqual(set(self.root.iterdir()), {module.parent, self.output, other})

    def test_failure_preserves_changed_files_and_unrelated_certificate_contents(self):
        module = self.stage("compile")
        edited = self.output.with_suffix(".async.json")
        replaced = self.output.with_suffix(".llbc")
        notes = self.output.with_suffix(".certified") / "work/notes"
        link = os.link

        def fail(source, dest):
            if dest == self.output:
                edited.write_text("edited in place")
                replaced.unlink()
                replaced.write_text("replacement")
                notes.write_text("foreign")
                raise OSError("interrupted")
            link(source, dest)

        with patch.object(os, "link", fail), self.assertRaisesRegex(OSError, "interrupted"):
            compile_async.publish(module, self.output, True, True)
        self.assertEqual(edited.read_text(), "edited in place")
        self.assertEqual(replaced.read_text(), "replacement")
        self.assertEqual(notes.read_text(), "foreign")
        self.assertEqual(list(notes.parent.iterdir()), [notes])
        self.assertEqual(set(self.root.iterdir()), {module.parent, edited, replaced, notes.parent.parent})

    def test_concurrent_publishers_cannot_mix_outputs(self):
        # Let both publishers finish preflight on an empty destination.
        barrier = threading.Barrier(2, timeout=5)
        check = compile_async.check_paths

        def together(output):
            check(output)
            barrier.wait()

        def attempt(module):
            extra = module.parent.name == "full"
            try:
                compile_async.publish(module, self.output, extra, extra)
                return module.parent.name
            except FileExistsError as error:
                self.assertEqual(Path(error.filename2), self.output.with_suffix(".lowered.rs"))
                return None

        with patch.object(compile_async, "check_paths", together), ThreadPoolExecutor(2) as pool:
            results = list(pool.map(attempt, [self.stage("full"), self.stage("plain")]))
        self.assertEqual(results.count(None), 1)
        winner = next(r for r in results if r)
        for suffix in compile_async.OUTPUTS:
            path = self.output.with_suffix(suffix)
            if winner == "plain" and suffix in [".certified", ".upstream.llbc"]:
                self.assertFalse(os.path.lexists(path))
            elif suffix == ".certified":
                for file in ["report.json", "work/Proof.lean", ".vetch-manifest.json"]:
                    self.assertEqual((path / file).read_text(), winner)
            else:
                self.assertEqual(path.read_text(), winner)


if __name__ == "__main__":
    unittest.main()
