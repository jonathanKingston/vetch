"""Test the edit-cycle workflow without requiring a Charon bundle."""
from contextlib import redirect_stderr, redirect_stdout
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
import threading
import tomllib
import unittest
from unittest.mock import patch

import lean_checker
from toolchain_preflight import local_pins
import validate
import verify
import verify_certificates as certificates
import verify_syntax as syntax
from validation_timing import TIMINGS


class SyntaxBatchTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(redirect_stdout(io.StringIO()))
        self.enterContext(redirect_stderr(io.StringIO()))
        self.enterContext(patch.object(TIMINGS, "records", []))
        self.base = ["syntax", "--aeneas-dir", "/test/bundle with spaces"]

    def test_cli_rejects_unknown_or_misplaced_selection_before_building(self):
        for args in [["syntax"], [*self.base, "--case", "unknown"], [*self.base, "--jobs", "0"],
                     ["rust", "--case", "iterators"], [*self.base, "--model", "ScalarRanges"]]:
            with self.subTest(args=args), patch.object(validate, "execute") as execute:
                with self.assertRaises(SystemExit) as error:
                    validate.main(args)
                self.assertEqual(error.exception.code, 2)
                execute.assert_not_called()

    @staticmethod
    def build(command, **kwargs):
        if command[0] != "cargo" or "legacy-reference" in str(command):
            raise AssertionError(command)

    def test_prepares_once_and_runs_unique_cases_in_separate_directories(self):
        pins = local_pins()
        versions = [pins["rust"], f"{pins['charon_version']} ({pins['charon_commit']})"]
        barrier = threading.Barrier(2, timeout=5)
        folders = {}

        def compare(name, root, bundle, env, temp):
            self.assertEqual(bundle, Path(self.base[-1]))
            self.assertEqual(env["RUSTUP_TOOLCHAIN"], pins["rust"])
            self.assertEqual(list(temp.iterdir()), [])
            (temp / "independent.mjs").touch()
            folders[name] = temp
            barrier.wait()

        with patch.object(subprocess, "check_output", side_effect=versions), \
                patch.object(TIMINGS, "run", side_effect=self.build) as run, \
                patch.object(syntax, "run_case", side_effect=compare) as case:
            validate.main([*self.base, "--case", "ranges", "--case", "collections", "--case", "ranges"])
        self.assertEqual(case.call_count, 2)
        self.assertEqual(run.call_count, 1)
        cargo = run.call_args.args[0]
        self.assertEqual(cargo[:3], ["cargo", "build", "--locked"])
        self.assertEqual([arg for arg in cargo if str(arg).startswith("--bin")],
                         ["--bin=llbc-emit-js", "--bin=scalar-unit-check"])
        self.assertEqual(set(folders), {"ranges", "collections"})
        self.assertEqual(len(set(folders.values())), 2)
        self.assertTrue(all(not folder.exists() for folder in folders.values()))

    def test_isolated_core_comparisons_build_the_checker_without_the_unit_emitter(self):
        for name in ("collections", "integer_to_string", "str_parse", "u64_ops"):
            with self.subTest(name=name), patch.object(syntax, "extraction_env", return_value={}), \
                    patch.object(TIMINGS, "run") as build:
                syntax.prepare(validate.ROOT, Path(self.base[-1]), [name])
                bins = [arg for arg in build.call_args.args[0] if str(arg).startswith("--bin")]
                self.assertEqual(bins, ["--bin=llbc-emit-js", "--bin=scalar-unit-check"])

    def test_every_case_runs_and_builds_its_required_binaries(self):
        pins = local_pins()
        versions = [pins["rust"], f"{pins['charon_version']} ({pins['charon_commit']})"]
        with patch.object(subprocess, "check_output", side_effect=versions), \
                patch.object(TIMINGS, "run", side_effect=self.build) as run, patch.object(syntax, "run_case") as case:
            validate.main([*self.base, "--jobs", "1"])
        self.assertEqual(tuple(c.args[0] for c in case.call_args_list), syntax.CASES)
        for name in set(syntax.CASES) - {"checked_add"}:
            with self.subTest(name=name), patch.object(verify, f"verify_{name}", autospec=True) as helper, \
                    patch.object(verify, "extract_fixture", autospec=True) as extract:
                syntax.run_case(name, validate.ROOT, Path(self.base[-1]), {}, Path("fresh"))
                helper.assert_called_once()
                if name in {"typed_host", "host_callbacks"}:
                    extract.assert_called_once_with(name, Path(self.base[-1]), {}, Path("fresh"))
                    helper.assert_called_once_with(validate.ROOT / "target/emitter/debug/llbc-emit-js",
                                                   extract.return_value, Path("fresh"))
        for binary in ("llbc-emit-js", "scalar-core-check", "scalar-unit-check", "scalar-unit-emit"):
            self.assertIn(f"--bin={binary}", run.call_args_list[0].args[0])

    def test_setup_failures_stop_before_comparisons(self):
        with patch.object(subprocess, "check_output", return_value="wrong nightly"), \
                patch.object(TIMINGS, "run") as run, patch.object(syntax, "run_case") as case:
            with self.assertRaisesRegex(SystemExit, "Charon toolchain-version"):
                validate.main(self.base)
            run.assert_not_called()
            case.assert_not_called()

    def test_checks_continue_after_refusal_and_process_failures_and_report_failed_groups(self):
        def prepare(root, bundle, cases):
            return {}

        with tempfile.TemporaryDirectory() as tmp, patch.object(syntax, "prepare", prepare), \
                patch.object(syntax, "run_case", side_effect=[SystemExit("refused"), None,
                             subprocess.CalledProcessError(9, "node")]) as case:
            report = Path(tmp) / "timings.json"
            with self.assertRaises(SystemExit) as failed:
                validate.main([*self.base, "--case", "iterators", "--case", "collections", "--case", "ranges",
                               "--jobs", "1", "--timings-json", str(report)])
            self.assertEqual(case.call_count, 3)
            self.assertIn("'/test/bundle with spaces' --jobs 1 --case iterators --case ranges", str(failed.exception))
            records = json.loads(report.read_text())["records"]
            self.assertEqual([r["status"] for r in records], ["failed", "passed", "failed", "failed"])


class CertificateBatchTests(unittest.TestCase):
    def setUp(self):
        self.enterContext(redirect_stdout(io.StringIO()))
        self.enterContext(redirect_stderr(io.StringIO()))
        self.enterContext(patch.object(TIMINGS, "records", []))
        self.enterContext(patch.dict(os.environ, LEAN_PATH="/stale", VETCH_CACHE_SCALAR="1"))
        base = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = base / "project 🦀"
        self.bundle = base / "bundle 🦀"
        self.backend = self.bundle / "backends/lean"
        (self.root / "proof").mkdir(parents=True)
        (self.root / "proof/Example.lean").touch()
        self.backend.mkdir(parents=True)
        self.pins = local_pins()
        for directory in [self.root, self.backend]:
            (directory / "lean-toolchain").write_text(self.pins["lean"] + "\n")
        (self.backend / "lake-manifest.json").write_text("{}")
        self.enterContext(patch.object(validate, "ROOT", self.root))
        self.enterContext(patch.object(lean_checker, "probe_lean", return_value=self.pins["lean"].split(":v")[1]))
        self.base = ["certificates", "--aeneas-dir", str(self.bundle)]

    def versions(self):
        return [self.pins["rust"], f"{self.pins['charon_version']} ({self.pins['charon_commit']})",
                "aeneas " + self.pins["aeneas"]]

    def test_cli_requires_a_bundle_and_known_fixture_names(self):
        for args in [["certificates"], [*self.base, "--fixture", "unknown"],
                     [*self.base, "--fixture", "CheckedAdd.missing"],
                     [*self.base, "--fixture", "CheckedAdd,Sections"],
                     [*self.base, "--case", "assertions"], ["rust", "--fixture", "CheckedAdd"]]:
            with self.subTest(args=args), patch.object(validate, "execute") as execute:
                with self.assertRaises(SystemExit) as error:
                    validate.main(args)
                self.assertEqual(error.exception.code, 2)
                execute.assert_not_called()

    def test_shared_dependencies_and_fresh_certification_for_each_selection(self):
        projects, outputs = set(), set()
        selections = [
            (["CheckedAdd.checked_add", "CheckedAdd.checked_add"], ["llbc-emit-js"]),
            (["Sections.flip"], ["scalar-unit-emit"]),
            (["CheckedAdd", "Sections.flip"], ["llbc-emit-js", "scalar-unit-emit"]),
            ([], ["llbc-emit-js", "scalar-unit-emit"]),
        ]
        for names, binaries in selections:
            with self.subTest(names=names), patch.object(subprocess, "check_output", side_effect=self.versions()), \
                    patch.object(TIMINGS, "run") as run:
                validate.main([*self.base, "--jobs", "1", *[arg for n in names for arg in ("--fixture", n)]])
                commands = [call.args[0] for call in run.call_args_list]
                lake, *builds, harness = commands
                self.assertEqual(lake[:2], ["lake", "--dir"])
                projects.add(lake[2])
                self.assertIn("--rehash", lake)
                self.assertIn("+ExportAeneasScalar:olean", lake)
                self.assertIn("+AeneasJsCoreCheck:olean", lake)
                build, = builds
                self.assertEqual(build[:3], ["cargo", "build", "--locked"])
                self.assertEqual([build[i+1] for i, arg in enumerate(build) if arg == "--bin"], binaries)
                self.assertEqual(build[build.index("--features") + 1], "backend-js/compact-control")
                compact = self.root / "target/compact-scanner"
                self.assertEqual(build[build.index("--target-dir") + 1], compact)
                self.assertEqual(harness[:3], lake[:3])
                self.assertIn("env", harness)
                self.assertIn(self.root / "tools/certify_aeneas_units.py", harness)
                self.assertEqual(harness[-2:], ["--only", ",".join(dict.fromkeys(names or certificates.FIXTURES))])
                self.assertEqual(harness[-4:-2], [compact / "debug/scalar-unit-emit",
                                                compact / "debug/llbc-emit-js"])
                self.assertEqual(harness[-5].name, "units")
                self.assertFalse(harness[-5].parent.exists())
                outputs.add(harness[-5].parent)
                for call in run.call_args_list:
                    env = call.kwargs["env"]
                    self.assertNotIn("LEAN_PATH", env)
                    self.assertEqual(env["VETCH_AENEAS_FIXTURE_WORKERS"], "1")
                    self.assertTrue(call.kwargs["check"])
        self.assertEqual(len(projects), 1)
        self.assertEqual(len(outputs), len(selections))
        config = tomllib.loads((projects.pop() / "lakefile.toml").read_text())
        self.assertEqual(config["srcDir"], str(self.root / "proof"))
        self.assertEqual(config["require"], [{"name": "aeneas", "path": str(self.backend)}])
        self.assertEqual(config["lean_lib"][0]["roots"], ["Example"])

    def test_preflight_rehashes_the_selected_imports_when_switching_modes(self):
        core = {"ExportAeneasScalar", "JsCoreParse", "AeneasJsCoreCheck"}
        common = {"JsCoreRecordReturn", "JsCoreFlagged"}
        driver = {"ValidateAeneasJsMain"}
        records = common | {"JsCoreRecordEntry", "JsCoreRecordChoice"}
        maps, text = {"AeneasJsCoreMaps"}, {"JsCoreText"}
        checked, wrapping = {"AeneasCheckedNeg"}, {"AeneasWrappingNeg"}
        proofs = common | {"AeneasEncoding", "AeneasFunctionalLoops", "AeneasPrivateDecoders",
                           "AeneasFrontRemoval", "JsCoreDecide", "JsCore.Reflect", "AeneasJsCoreFields", "AeneasJsCorePaths"}
        cases = [
            ("certificates", ["CheckedAdd"], maps | text | proofs),
            ("certificates", ["WordNegation"], maps | text | proofs | checked | wrapping),
            ("certificate-preflight", ["WordNegation.checked_neg_i32"], checked),
            ("certificate-preflight", ["WordNegation.wrapping_neg_u32"], wrapping),
            ("certificate-preflight", ["Moves.plus", "Fields.plus", "Stores.plus", "Paths.plus"], set()),
            ("certificate-preflight", ["Moves.keep"], text),
            ("certificate-preflight", ["TextMaps"], maps),
            ("certificate-preflight", ["Paths.choose"], records),
            ("certificate-preflight", ["Sections", "TextMaps.replace", "Moves.keep", "Moves.keep"], records | maps | text),
            ("certificate-preflight", ["DefaultLoops.nested"], set()),
            ("certificate-preflight", [], records | maps | text | checked | wrapping),
        ]
        projects = set()
        for suite, names, extra in cases:
            with self.subTest(suite=suite, names=names), patch.object(TIMINGS, "run") as run, \
                    patch.object(subprocess, "check_output", side_effect=self.versions()):
                validate.main([suite, *self.base[1:], *[arg for n in names for arg in ("--fixture", n)]])
                lake, _, harness = run.call_args_list
                cmd = lake.args[0]
                projects.add(cmd[2])
                self.assertIn("--rehash", cmd)
                self.assertNotIn("LEAN_PATH", lake.kwargs["env"])
                self.assertNotIn("LEAN_PATH", harness.kwargs["env"])
                targets = [arg for arg in cmd if str(arg).endswith(":olean")]
                if suite == "certificate-preflight":
                    extra = extra | driver
                self.assertCountEqual(targets, [f"+{module}:olean" for module in core | extra])
        self.assertEqual(len(projects), 1)

    def test_preflight_routes_same_selection_to_diagnostics_without_receipts(self):
        args = ["certificate-preflight", "--aeneas-dir", str(self.bundle), "--jobs", "1",
                "--fixture", "Moves.keep", "--fixture", "DefaultLoops.nested", "--fixture", "Moves.keep"]
        with patch.object(subprocess, "check_output", side_effect=self.versions()), \
                patch.object(TIMINGS, "run") as run:
            validate.main(args)
        _, build, harness = [c.args[0] for c in run.call_args_list]
        self.assertEqual([build[i + 1] for i, arg in enumerate(build) if arg == "--bin"],
                         ["llbc-emit-js", "scalar-unit-emit"])
        driver = harness[2] / ".lake/build/lib/lean/ValidateAeneasJsMain.olean"
        self.assertEqual(harness[-5:], ["--preflight", "--lake-driver", driver,
                                        "--only", "Moves.keep,DefaultLoops.nested"])
        with patch.dict(os.environ, {"VETCH_AENEAS_FIXTURE_MANIFEST": "evidence.json"}), \
                patch.object(certificates, "check") as check:
            with self.assertRaisesRegex(SystemExit, "cannot produce a certification manifest"):
                validate.main(args)
            check.assert_not_called()

    def test_project_identity_and_toolchain_guard(self):
        def project():
            return lean_checker.checker_project(self.root, self.bundle)

        before = project()
        (self.backend / "lake-manifest.json").write_text('{"rev":"different"}')
        after = project()
        self.assertNotEqual(before, after)
        (self.root / "proof/Additional.lean").touch()
        self.assertNotEqual(project(), after)
        (self.backend / "lean-toolchain").write_text("other")
        with self.assertRaisesRegex(SystemExit, "toolchain mismatch"):
            project()

    def test_wrong_extractor_and_failed_build_never_run_harness(self):
        with patch.object(TIMINGS, "run", side_effect=subprocess.CalledProcessError(1, "lake")) as run:
            with patch.object(subprocess, "check_output", side_effect=[*self.versions()[:2], "wrong"]):
                with self.assertRaisesRegex(SystemExit, "Aeneas"):
                    validate.main(self.base)
            run.assert_not_called()
            with patch.object(subprocess, "check_output", side_effect=self.versions()):
                with self.assertRaises(subprocess.CalledProcessError):
                    validate.main(self.base)
            run.assert_called_once()
            self.assertEqual(run.call_args.args[0][0], "lake")


if __name__ == "__main__":
    unittest.main()
