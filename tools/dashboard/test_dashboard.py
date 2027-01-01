"""Offline regression checks using the same snapshot and entry point as review."""
from copy import deepcopy
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

import render
from schema import FULL, GATE, PROOF, canonical, job, sha, successor, validate


class DashboardTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.snapshot = render.history()[-1]
        cls.data = render.load_snapshot(cls.snapshot / "evidence.json")

    def test_workflow_and_artifacts(self):
        src = self.data["source"]
        current, completed = str(src["proofRun"]), str(src["comparisonRun"])
        cases = [
            ("Wrong repository workflow", lambda s: s["runs"][current].update(event="pull_request")),
            ("Mismatched certificate role", lambda s: s["artifacts"]["certificates"].update(head="0" * 40)),
            ("Mixed job attempts", lambda s: job(s["runs"][current], PROOF).update(attempt=999999)),
            ("Certificate failure", lambda s: job(s["runs"][current], PROOF).update(result="failure")),
            ("Unverified benchmark", lambda s: job(s["runs"][completed], FULL).update(result="cancelled")),
            ("Missing gate", lambda s: s["runs"][completed]["jobs"].remove(job(s["runs"][completed], GATE))),
            ("Future archive", lambda s: s["artifacts"]["verification"].update(created="2099-01-01T00:00:00Z")),
            ("Artifact digest", lambda s: s["artifacts"]["previous"].update(sha256="invalid")),
            ("Unreviewed input", lambda s: s["assets"].update({"other": "0" * 40})),
        ]
        for label, change in cases:
            with self.subTest(label=label):
                data = deepcopy(self.data)
                change(data["source"])
                with self.assertRaises(ValueError):
                    validate(data)

    def test_metric_scope(self):
        cases = [
            ("Invented field", lambda d: d.update(unreviewed=True)),
            ("Negative gap", lambda d: d["registration"].update(total=0)),
            ("Registration", lambda d: d["registration"].update(percent=-1)),
            ("Routes counted twice", lambda d: d["coverage"]["local"].update(overlap=999999)),
            ("Export count", lambda d: d["coverage"].update(exports=1)),
            ("Invalid mutation count", lambda d: d["coverage"].update(mutations=True)),
            ("Missing control", lambda d: d["coverage"].update(exports_without_mutations=["example"])),
            ("Missing export", lambda d: d["coverage"].update(omitted_exports=["example"])),
            ("Manifest", lambda d: d.update(identical_manifest=not d["identical_manifest"])),
            ("Scanner scope", lambda d: d["comparison"]["scanner"]["llbc"].update(histories=999999)),
            ("Replay failure", lambda d: d["comparison"]["scanner"]["llbc"].update(browser="FAIL")),
            ("Changed workload", lambda d: d["comparison"]["benchmark"].update(n=20)),
            ("Missing duration", lambda d: d["comparison"]["emitter_seconds"].update(host=float("nan"))),
        ]
        for label, change in cases:
            with self.subTest(label=label):
                value = deepcopy(self.data)
                change(value)
                with self.assertRaises(ValueError):
                    validate(value)

    def test_missing_timing_and_separate_runs(self):
        data = deepcopy(self.data)
        data["comparison"]["emitter_seconds"] = dict(host=None, wasm=None)
        validate(data)
        html = render.dashboard(data, False)
        self.assertEqual(html.count("Unavailable"), 2)
        src = data["source"]
        for role in ("proofRun", "comparisonRun"):
            self.assertIn(f"/actions/runs/{src[role]}", html)
        self.assertIn("registered", html)
        self.assertIn("Export checks certified by Lean", html)
        self.assertIn("Work ahead · Experimental", render.notes(data, False))

    def test_older_runs_cannot_replace_newer_results(self):
        source = self.data["source"]
        changed = deepcopy(source)
        changed["as_of"] = "2099-01-01T00:00:00Z"
        successor(source, changed)
        changed["runs"][str(changed["proofRun"])]["start"] = "2000-01-01T00:00:00Z"
        with self.assertRaisesRegex(ValueError, "Run moved backwards"):
            successor(source, changed)

    def test_historical_input_drift(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            snapshot = root / self.snapshot.name
            snapshot.mkdir()
            data = deepcopy(self.data)
            data["comparison"]["counter_seeded_per_replay"] += 1
            (snapshot / "evidence.json").write_bytes(canonical(data))
            (snapshot / "outputs.json").write_bytes((self.snapshot / "outputs.json").read_bytes())
            with self.assertRaisesRegex(ValueError, "Historical evidence changed"):
                render.history(root)

    def test_entry_point(self):
        def run(*args, bad=None):
            proc = subprocess.run([sys.executable, "-B", str(render.HERE / "render.py"), *args],
                                  capture_output=True, text=True)
            if bad is None:
                self.assertEqual(proc.returncode, 0, proc.stderr)
            else:
                self.assertNotEqual(proc.returncode, 0)
                self.assertIn(bad, proc.stderr)

        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            expected = json.loads((self.snapshot / "outputs.json").read_bytes())
            for i in (1, 2):
                out = root / str(i)
                copy = root / f"{i}.html"
                run("--out", out, "--preview", copy)
                outputs = {p.relative_to(out).as_posix(): sha(p.read_bytes()) for p in out.rglob("*") if p.is_file()}
                self.assertEqual({**outputs, "reading-copy.html": sha(copy.read_bytes())}, expected)
                self.assertNotIn("<script", copy.read_text(encoding="utf-8"))
                self.assertNotIn("<script", (out / "changelog/index.html").read_text(encoding="utf-8"))
                html = (out / "dashboard/index.html").read_text(encoding="utf-8")
                self.assertEqual(html.count("<script"), 1)
                self.assertIn('<script type="module" src="../scanner/run.mjs"></script>', html)
                self.assertEqual((out / "dashboard/evidence.json").read_bytes(), canonical(self.data))
                home = (out / "index.html").read_text(encoding="utf-8")
                self.assertEqual(render.homepage(home), home)
                self.assertIn('href="dashboard/#dashboard"', home)
                self.assertIn('href="changelog/#changelog"', home)
            run("--out", out, bad="Use a new output directory")
            run("--record", self.snapshot / "evidence.json", bad="Recording requires")
            site = root / "site"
            render.inputs(self.data["source"]["assets"], site)
            for page in out.rglob("*"):
                if page.is_file():
                    dest = site / page.relative_to(out)
                    dest.parent.mkdir(exist_ok=True, parents=True)
                    dest.write_bytes(page.read_bytes())
            run("--check", "--site", site)
            (site / "dashboard/index.html").write_bytes(b"stale")
            run("--check", "--site", site, bad="Staged page drift")
            (site / "style.css").write_bytes(b"changed")
            run("--check", "--site", site, bad="Unexpected Git blob style.css")


if __name__ == "__main__":
    unittest.main()
