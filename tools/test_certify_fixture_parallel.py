"""Exercise the production Aeneas fixture scheduler without needing Lean."""
import contextlib
import io
import json
import os
from pathlib import Path
import re
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

import certify_aeneas_units as harness

ROOT = Path(__file__).resolve().parents[1]


class TraitMutationTests(unittest.TestCase):
    def swap(self, text):
        pattern, replacement = harness.MUTATIONS["trait instances swapped"]
        return re.subn(pattern, replacement, text, count=1)

    def test_duplicate_call_before_distinct_implementation(self):
        first = "const $a = $n_kernel($word);"
        middle = "\n    const $b = $n_kernel($word);\n    const $c = $add($a, $b);"
        last = "\n    const $d = $f_kernel($flag);"
        expected = first.replace("$n_kernel", "$f_kernel") + middle + last.replace("$f_kernel", "$n_kernel")
        self.assertEqual(self.swap(first + middle + last), (expected, 1))
        self.assertEqual(self.swap(first + last),
                         (expected.replace(middle, ""), 1))

    def test_not_an_instance_swap(self):
        first = "const $a = $n_kernel($word);"
        for other in ("$n_kernel($flag)", "$f_kernel($word)", "$n_kernel($word)"):
            text = first + "\n    const $d = " + other + ";"
            self.assertEqual(self.swap(text), (text, 0))
        blocks = first + "\n}\nfunction $next($flag) {\n    const $d = $f_kernel($flag);"
        self.assertEqual(self.swap(blocks), (blocks, 0))


class AeneasFixtureSchedulerTests(unittest.TestCase):
    def run_scheduler(self, workers, selection=(), failure=None, missing=False):
        first_two = threading.Barrier(2)
        counter = 0
        lock = threading.Lock()
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            manifest = out / "manifest.json"

            def fixture(root, bundle, target, emitter, default_emitter, scalar, env, case):
                nonlocal counter
                name, _, _, _, exports, *_ = case
                (target / name).mkdir()
                with lock:
                    index = counter
                    counter += 1
                if workers == 2 and index < 2:
                    first_two.wait(timeout=5)
                if failure == name:
                    raise RuntimeError("unexpected runner failure")
                exports = list(exports)
                return {"fixture": name, "exports": exports[:-1] if missing else exports,
                        "mutations": [[fn, "test refusal"] for fn in exports]}

            args = ["scheduler", str(ROOT), directory, directory, "compact", "default", "scalar"]
            if selection:
                args.extend(["--only", ",".join(selection)])
            with patch.dict(os.environ, {"VETCH_AENEAS_FIXTURE_WORKERS": str(workers),
                                         "VETCH_AENEAS_FIXTURE_MANIFEST": str(manifest)}), \
                    patch.object(sys, "argv", args), patch.object(harness, "certify_fixture", fixture), \
                    contextlib.redirect_stdout(io.StringIO()):
                if failure or missing:
                    with self.assertRaises(RuntimeError if failure else AssertionError):
                        harness.main()
                    self.assertFalse(manifest.exists())
                    return None
                harness.main()
            return manifest.read_bytes()

    def test_serial_parallel_manifest_parity_and_complete_fixture_inventory(self):
        serial = self.run_scheduler(1)
        self.assertEqual(serial, self.run_scheduler(2))
        expected = [(f[0], list(f[4])) for default in (False, True)
                    for f in harness.FIXTURES if (f[0] in harness.DEFAULT_EMITTER) == default]
        actual = [(r["fixture"], r["exports"]) for r in json.loads(serial)]
        self.assertEqual(actual, expected)

    def test_fixture_selection(self):
        names = tuple(f[0] for f in harness.FIXTURES[:2])
        self.assertEqual({f["fixture"] for f in json.loads(self.run_scheduler(2, selection=names))},
                         set(names))

    def test_worker_failure_and_missing_export_do_not_publish_manifest(self):
        self.run_scheduler(2, failure=harness.FIXTURES[0][0])
        self.run_scheduler(2, missing=True)
