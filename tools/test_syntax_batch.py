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

import crate_parity
import lean_checker
import probe_crates
from toolchain_preflight import local_pins
import validate
import verify
import verify_async_mutations as async_edits
import verify_certificates as certificates
import verify_syntax as syntax
from validation_timing import TIMINGS


from llbc_fixtures import function_slots as _function_slots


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

    def test_offline_crate_oracle_only_uses_already_locked_dependencies(self):
        def dependencies(path):
            packages = tomllib.loads((validate.ROOT / path).read_text())["package"]
            return {(p["name"], p["version"], p["source"], p["checksum"]) for p in packages if "source" in p}

        oracle = dependencies("tools/crate-parity/Cargo.lock")
        self.assertTrue({"nom", "oxc_data_structures", "minimal-lexical", "phf_shared",
                         "bytecount", "vsimd", "percent-encoding", "unicode-ident"}
                        <= {p[0] for p in oracle})
        self.assertTrue(oracle <= dependencies("emitter/Cargo.lock"))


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
            (["MinimalLexical.nth_bit"], ["llbc-emit-js"]),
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
        self.assertEqual(config["require"], [{"name": "aeneas", "path": str(self.backend.resolve())}])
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
            ("certificates", ["VecSort", "MutString"], maps | text | proofs | {"AeneasSortJs", "AeneasJsCoreCells"}),
            ("certificate-preflight", ["VecSort"], {"JsCoreSort", "AeneasSort"}),
            ("certificate-preflight", ["MutString"], {"AeneasJsCoreCells"}),
            ("certificate-preflight", [], records | maps | text | checked | wrapping |
                {"JsCoreSort", "AeneasSort", "AeneasJsCoreCells"}),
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


class AsyncMutationTests(unittest.TestCase):
    def test_each_mutant_changes_a_real_call_before_lean_runs(self):
        # Exercise the shared entry layout and Node witnesses without building Rust.
        folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        module = folder / "ready.mjs"
        script = "function $check_checkU32(x) { if (!Number.isInteger(x)) throw Error(); }\n"
        for name, args, result in [
            ("add", ["$x"], "($x + 1) >>> 0"),
            ("add_step", ["$p", "$e"], "$p === 0 && $e === 0 ? 2 : $p === 0 && $e === 2 ? 3 : $p"),
            ("add_wake", ["$p", "$e"], "false"),
        ]:
            params = ", ".join(args)
            script += f"function ${name}({params}) {{ return {result}; }}\n"
            script += f"function ${name}_entry({params}) {{\n"
            script += "".join(f"\t$check_checkU32({arg});\n" for arg in args)
            script += f"\treturn ${name}({params});\n}}\nexport {{ ${name}_entry as {name} }};\n"
        module.write_text(script)
        plan = {"tasks": [{"name": "add", "kind": "ready", "ops": [{"op": "wrapping_add", "operand": 1}]}]}
        with patch.object(async_edits, "generate") as generation, patch.object(async_edits, "refute") as check:
            async_edits.verify(module, plan, os.environ)
            generation.assert_called_once()
            self.assertFalse(generation.call_args.kwargs["sequence"])
            self.assertTrue(all(not call.kwargs["sequence"] for call in check.call_args_list))
            self.assertEqual([c.args[2].export for c in check.call_args_list],
                             ["add", "add_step", "add_step", "add_wake"])
            self.assertEqual(module.read_text(), script)
            self.assertTrue(all(not c.args[1].exists() for c in check.call_args_list))
            check.reset_mock()
            generation.reset_mock()
            with patch.object(async_edits, "edit", return_value=script), \
                    self.assertRaisesRegex(AssertionError, "missing counterexample for add"):
                async_edits.verify(module, plan, os.environ)
            module.write_text(script + script)
            with self.assertRaisesRegex(AssertionError, "one shared entry"):
                async_edits.verify(module, plan, os.environ)
            check.assert_not_called()
            generation.assert_not_called()

    def test_suspension_controls_distinguish_wake_and_completion(self):
        for kind in ("pending_once", "wake_once", "never"):
            changes = list(async_edits.changes({"name": "f", "kind": kind, "ops": []}))
            self.assertEqual(len(changes), 4 if kind == "never" else 5)
            self.assertEqual([(c.args, c.before, c.after) for c in changes if c.export == "f_step"],
                             [((0, 0), 1, 2), ((1, 2), 3, 1),
                              ((1, 0), 1, 2) if kind == "never" else ((1, 0), 2, 1)])
            wake, = (c for c in changes if c.export == "f_wake")
            self.assertIs(wake.before, kind == "wake_once")
            self.assertIs(wake.after, not wake.before)

    def test_signal_delivery_requires_a_new_poll_and_waker_replacement(self):
        task = {"name": "gate", "input": "receiver", "kind": "controlled",
                "ops": [{"op": "wrapping_add", "operand": 1}]}
        edits = list(async_edits.changes(task))
        self.assertEqual([(c.export, c.args, c.before, c.after) for c in edits], [
            ("gate", (0xffff_ffff,), 0, 1),
            ("gate_step", (0, 0), 1, 2),
            ("gate_step", (1, 1), 4, 1),
            ("gate_step", (4, 0), 2, 1),
            ("gate_step", (4, 2), 3, 4),
            ("gate_wake", (1, 1), True, False),
            ("gate_register", (1, 0), True, False),
        ])

    def test_two_waits_mutate_delivery_order_registration_and_retained_value(self):
        for combine, value in [("wrapping_add", 1), ("wrapping_sub", 0xffff_fffd)]:
            with self.subTest(combine=combine):
                task = {"name": "pair", "kind": "sequence", "combine": combine}
                edits = list(async_edits.changes(task))
                self.assertEqual([(c.export, c.args, c.before, c.after) for c in edits], [
                    ("pair", (0xffff_ffff, 2), value, value ^ 1),
                    ("pair_step", (0, 0), 1, 5),
                    ("pair_step", (1, 3), 1, 4),
                    ("pair_step", (4, 0), 5, 2),
                    ("pair_step", (5, 1), 5, 6),
                    ("pair_step", (5, 3), 6, 5),
                    ("pair_step", (5, 2), 3, 5),
                    ("pair_step", (3, 0), 3, 2),
                    ("pair_wake", (1, 1), True, False),
                    ("pair_wake", (5, 3), True, False),
                    ("pair_register", (0, 0), True, False),
                    ("pair_register", (4, 0), True, False),
                    ("pair_register", (5, 0), True, False),
                ])

    def test_one_mutation_generator_requires_every_fresh_output(self):
        for fault in ("", "stale", "missing", "summary", "stderr", "failed"):
            with self.subTest(fault=fault), tempfile.TemporaryDirectory() as scratch:
                folder = Path(scratch)
                cases = []
                for index in range(2):
                    js = folder / str(index) / "change.mjs"
                    js.parent.mkdir()
                    cases.append((js, async_edits.Change("add", "result", (index,), 1, 2)))
                if fault == "stale":
                    (folder / "1/Gadd.lean").touch()

                def invoke(command, env):
                    self.assertFalse(any(str(arg).startswith("-M") for arg in command))
                    self.assertEqual(command[-2], "--batch")
                    rows = json.loads(command[-1].read_text())
                    self.assertEqual(len(rows), 2)
                    for row, (path, _) in zip(rows, cases, strict=True):
                        self.assertEqual(row[:2], ["--reflected-kernel", "Gadd"])
                        self.assertEqual(row[-2:], [str(path), "change.mjs"])
                        self.assertEqual(Path(row[2]), path.with_name("Gadd.lean"))
                        if fault != "missing" or path == cases[0][0]:
                            Path(row[2]).touch()
                    summary = "Aeneas exports certified: 1 (add); not certified: 0.\n"
                    return subprocess.CompletedProcess(command, int(fault == "failed"),
                        summary * (1 if fault == "summary" else 2), "error" if fault == "stderr" else "")

                with patch.object(async_edits, "run", side_effect=invoke) as driver:
                    if fault:
                        with self.assertRaises(AssertionError):
                            async_edits.generate(folder, {}, folder, cases)
                    else:
                        async_edits.generate(folder, {}, folder, cases)
                    self.assertEqual(driver.call_count, 0 if fault == "stale" else 1)

    def test_only_the_named_translation_failure_counts(self):
        folder = Path(self.enterContext(tempfile.TemporaryDirectory()))
        change = async_edits.Change("add", "result", (0,), 1, 2)
        proof = folder / "Gadd.lean"
        def exercise(theorem="add_checks", prop="AeneasJsCoreCheck.chkTop", include="edited.mjs",
                     code=1, parsed="propext, Classical.choice, Quot.sound", artifact="Artifactadd"):
            source = ('import JsCore.Reflect\nimport JsCoreParse\nimport AeneasJsCoreCheck\n'
                      f'import {artifact}\n\nset_option maxRecDepth 100000\n\n'
                      'namespace Gadd\nopen JsCore\n\n-- Source.\n'
                      'def javascript0 : String := ""\n\ndef characters0 : List Char := []\n\n'
                      'theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl\n\n'
                      '-- Independently read the browser artifact during elaboration.\n'
                      f'theorem bytes_match0 : javascript0 = include_str "{include}" := by rfl\n\n'
                      'def modules : List (String × List Char) := [("edited.mjs", characters0)]\n\n'
                      '/-- The program the shared JsCore parser reads from those bytes. -/\n'
                      'def program : Program := [("edited.mjs", jsCoreModule! javascript0)]\n\n'
                      'theorem parses : parseProgramChars modules = some program :=\n  by check_js_parse\n'
                      '#print axioms Gadd.parses\n'
                      f"theorem e0_{theorem} : {prop}\n    x := by\n  decide_closed_kernel\n")
            proof.write_text(source)
            line = len(source.splitlines())
            message = (f"'{proof.stem}.parses' depends on axioms: [{parsed}]\n"
                       f"{proof}:{line}:2: error: (kernel) application type mismatch id (Eq.refl true)\n"
                       f"argument has type true = true but function has type decide ({prop} x) = true\n")
            checked = subprocess.CompletedProcess([], code, message, "")
            with patch.object(async_edits, "kernel", return_value=checked) as kernel, redirect_stdout(io.StringIO()):
                async_edits.refute({}, folder / "edited.mjs", change)
                self.assertEqual(kernel.call_args.kwargs, {})
                def check_part(env, out, file, *, module=None, memory_mb):
                    self.assertEqual(memory_mb, 4096)
                    if module is not None:
                        self.assertEqual(module, folder / "MutationInput.olean")
                        self.assertNotIn("import Artifactadd", file.read_text())
                        self.assertIn('include_str "edited.mjs"', file.read_text())
                        self.assertIn("by check_js_parse", file.read_text())
                        return subprocess.CompletedProcess([], 0, message.splitlines(True)[0], "")
                    self.assertEqual(file, folder / "translation" / proof.name)
                    self.assertTrue(file.read_text().startswith("import MutationInput\n"))
                    self.assertEqual(env["LEAN_PATH"].split(os.pathsep), [str(folder), "deps"])
                    location = f"{file}:{len(file.read_text().splitlines())}:2:"
                    return subprocess.CompletedProcess([], code, message.replace(f"{proof}:{line}:2:", location), "")

                kernel.side_effect = check_part
                async_edits.refute({"LEAN_PATH": "deps"}, folder / "edited.mjs", change, sequence=True)

        exercise()
        good = "'Gadd.parses' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        for rc, stdout, stderr in ((-6, good, "lean::memory_exception"), (1, good, ""), (0, "", ""),
                                   (0, good, "warning"), (0, good * 2, ""), (0, good.replace("propext", "sorryAx"), "")):
            with self.subTest(rc=rc, stdout=stdout, stderr=stderr), tempfile.TemporaryDirectory() as tmp:
                root = Path(tmp)
                (root / proof.name).write_text(proof.read_text())
                result = subprocess.CompletedProcess([], rc, stdout, stderr)
                with patch.object(async_edits, "kernel", return_value=result) as checker:
                    with self.assertRaisesRegex(AssertionError, "sequence parse failed"):
                        async_edits.refute({"LEAN_PATH": "deps"}, root / "edited.mjs", change, sequence=True)
                    checker.assert_called_once()
                    self.assertFalse((root / "translation").exists())
        # The shared kernel checker rejects an unrelated theorem or export.
        # A genuine computation failure for this export passes that first
        # filter but still cannot satisfy the async translation check.
        with self.assertRaisesRegex(AssertionError, "expected a kernel refutation"):
            exercise(theorem="other_checks")
        for name, reason in (("other", "symbolic execution of a different export"),
                             ("add", "only the export translation check")):
            prop = f'Option.map Tree.canon (symExport 1000 program "edited.mjs" "{name}" [])'
            with self.subTest(name=name), self.assertRaisesRegex(AssertionError, reason):
                exercise(theorem="add_computes", prop=prop)
        for args in ({"artifact": "Artifactother"}, {"include": "original.mjs"}, {"code": 0}, {"code": 2}, {"parsed": "sorryAx"}):
            with self.subTest(args=args), self.assertRaises(AssertionError):
                exercise(**args)


class RegistryExtractionTests(unittest.TestCase):
    def setUp(self):
        self.temp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.emitter = self.temp / "emitter"
        self.guarded = self.enterContext(patch.object(crate_parity, "_verify_ptrhash"))
        self.emitted = []

    def replay(self, corrupt=None, *, mismatch=None):
        def run(command, **kwargs):
            if command[:2] == ["cargo", "metadata"]:
                package = {"name": "bytecount", "source": "registry+test", "id": "bytecount-id"}
                return subprocess.CompletedProcess(command, 0, json.dumps({"packages": [package]}))
            if command[0] == self.temp / "charon":
                package = command[command.index("-p") + 1]
                crate = package.replace("-", "_")
                roots = [arg.split("=", 1)[1] for arg in map(str, command) if arg.startswith("--start-from=")]
                if package == "oxc_data_structures":
                    hints = ["oxc_data_structures::branch_hints::likely",
                             "oxc_data_structures::branch_hints::unlikely"]
                    if roots:
                        self.assertEqual(roots, hints)
                    else:
                        roots = ["oxc_data_structures::str::const_str_eq", *hints]
                elif package == "percent-encoding":
                    self.assertEqual(roots, ["percent_encoding::percent_encode_byte"])
                elif package == "unicode-ident":
                    self.assertEqual(roots, ["unicode_ident::is_xid_start", "unicode_ident::is_xid_continue"])
                elif package == "vsimd":
                    self.assertEqual(roots, ["vsimd::hex::unhex"])
                elif package == "bytecount":
                    self.assertEqual(roots, ["bytecount::naive::naive_count", "bytecount::naive::naive_count_32",
                                             "bytecount::naive::naive_num_chars"])
                elif package == "phf_shared":
                    self.assertEqual(roots, ["phf_shared::displace"])
                else:
                    module, names = (("character", crate_parity.NOM_PREDICATES) if package == "nom"
                                     else ("mask", crate_parity.MASKS))
                    self.assertEqual(roots, [f"{crate}::{module}::{n}" for n in names])
                arity = {"oxc_data_structures": 2, "phf_shared": 4, "bytecount": 2}.get(package, 1)
                unary = ("::naive_num_chars", "::likely", "::unlikely")
                functions = [{"item_meta": {"is_local": True, "has_errors": False,
                              "name": [{"Ident": [part, 0]} for part in path.split("::")]},
                              "signature": {"inputs": ["a"] * (1 if path.endswith(unary) else arity)}}
                             for path in roots]
                source = {"crate_name": crate}
                data = {"translated": source, "has_errors": False}
                if corrupt:
                    corrupt(data, source, functions)
                source["fun_decls"] = _function_slots(functions)
                output, = (str(arg).split("=", 1)[1] for arg in command if str(arg).startswith("--dest-file="))
                Path(output).write_text(json.dumps(data))
            elif command[0] == self.emitter:
                self.emitted.append(command[1].stem)
                if command[1].stem == "bytecount":
                    command[2].write_bytes(b"javascript")
                    command[2].with_suffix(".d.mts").write_bytes(b"declarations")
                if "--cargo-roots" in command:
                    report = self.temp / "public-bytecount-arities.json"
                    names = {"naive_count": 2, "naive_count_32": 2, "naive_num_chars": 1}
                    self.assertEqual(command[3:], [
                        self.temp / "bytecount.json", "--cargo-roots", self.temp / "charon",
                        "bytecount-id", "--locked", "--offline", "--export-arities", report,
                        *(f"crate::{name}" for name in names),
                    ])
                    report.write_text(json.dumps(names))
                    for suffix in (".llbc", ".mjs", ".d.mts"):
                        original = (self.temp / f"bytecount{suffix}").read_bytes()
                        command[1].with_suffix(suffix).write_bytes(b"changed" if mismatch == suffix else original)
            return subprocess.CompletedProcess(command, 0, b"")

        with (patch.object(TIMINGS, "run", side_effect=run),
              patch.object(crate_parity, "_check_mutations") as guard,
              patch.object(crate_parity, "verify_char_predicates") as chars,
              patch.object(crate_parity, "verify_byte_tables") as tables,
              patch.object(crate_parity, "verify_text_tables") as windows,
              patch.object(crate_parity, "verify_byte_folds") as folds):
            crate_parity.verify(self.temp, self.temp, {}, self.temp, emitter=self.emitter)
        chars.assert_called_once()
        self.assertEqual(chars.call_args.args[4], self.emitter)
        self.assertIs(chars.call_args.args[5], crate_parity.extraction_arities)
        windows.assert_called_once()
        self.assertEqual(windows.call_args.args[4], self.emitter)
        self.assertIs(windows.call_args.args[5], crate_parity.extraction_arities)
        tables.assert_called_once()
        self.assertEqual(tables.call_args.args[4], self.emitter)
        self.assertIs(tables.call_args.args[5], crate_parity.extraction_arities)
        folds.assert_called_once()
        self.assertEqual(folds.call_args.args[3], self.temp / "bytecount.llbc")
        self.assertEqual(folds.call_args.args[5], self.emitter)
        self.assertEqual([call.args[3] for call in guard.call_args_list],
                         [self.temp / "oxc_data_structures.llbc", self.temp / "phf_shared.llbc"])
        for call in guard.call_args_list:
            self.assertEqual(call.kwargs["emitter"], self.emitter)

    def test_full_oxc_and_selected_registry_roots(self):
        self.replay()
        self.assertEqual(self.emitted, ["nom", "oxc_data_structures", "oxc-hints", "minimal-lexical",
                                        "phf_shared", "bytecount", "public-bytecount", "unicode-ident", "vsimd",
                                        "percent-encoding"])
        self.assertEqual(sum(map(len, probe_crates.SAMPLES.values())), 26)

    def test_misidentified_oxc_hint_is_not_flattened(self):
        def corrupt(_doc, source, functions):
            if source["crate_name"] == "oxc_data_structures":
                functions[-1]["item_meta"]["name"][1]["Ident"][0] = "str"
        with self.assertRaisesRegex(ValueError, "Expected one error-free local definition"):
            self.replay(corrupt)
        self.assertNotIn("oxc_data_structures", self.emitted)

    def test_public_bytecount_paths_match_each_definition_artifact(self):
        for suffix in (".llbc", ".mjs", ".d.mts"):
            folder = self.temp / suffix
            folder.mkdir()
            with (self.subTest(suffix=suffix), patch.object(self, "temp", folder),
                  self.assertRaisesRegex(ValueError, "paths disagree")):
                self.replay(mismatch=suffix)

    def test_mixed_bytecount_arities_are_checked(self):
        def corrupt(_doc, source, functions):
            if source["crate_name"] == "bytecount":
                functions[-1]["signature"]["inputs"].append("extra")
        with self.assertRaisesRegex(ValueError, "Unexpected Rust signatures for bytecount"):
            self.replay(corrupt)
        self.assertNotIn("bytecount", self.emitted)

    def test_guarded_registry_roots_use_the_selected_compiler(self):
        self.replay()
        self.guarded.assert_called_once()
        self.assertEqual(self.guarded.call_args.args[1:], (self.temp, self.emitter, self.temp))

    def test_invalid_llbc_stops_before_emission(self):
        for case, corrupt in [
            ("extraction error", lambda d, s, f: d.update(has_errors=True)),
            ("wrong crate", lambda d, s, f: s.update(crate_name="other")),
            ("missing root", lambda d, s, f: f.pop()),
            ("duplicate root", lambda d, s, f: f.append(f[0])),
            ("nonlocal root", lambda d, s, f: f[0]["item_meta"].update(is_local=False)),
            ("root error", lambda d, s, f: f[0]["item_meta"].update(has_errors=True)),
            ("wrong module", lambda d, s, f: f[0]["item_meta"]["name"].pop(1)),
            ("wrong arity", lambda d, s, f: f[0]["signature"]["inputs"].clear()),
        ]:
            with self.subTest(case=case), self.assertRaises(ValueError):
                self.replay(corrupt)
            self.assertEqual(self.emitted, [])


class CrateProbeTests(unittest.TestCase):
    def setUp(self):
        self.temp = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.enterContext(redirect_stderr(io.StringIO()))
        self.reason = "LLBC emission failed: missing public module or same-name re-export evidence\n"

    def test_refuse_unpinned_dependencies(self):
        def drift(command, **kwargs):
            self.assertIn("--offline", command)
            lock = self.temp / "Cargo.lock"
            lock.write_text(lock.read_text().replace('checksum = "', 'checksum = "bad', 1))

        with self.assertRaisesRegex(ValueError, "emitter/Cargo.lock"):
            probe_crates.prepare_manifest(self.temp, drift)

    def simulate(self, case, *, status=1, reason=None, source="source", js=None, arities=None,
                 stdout="", partial=None):
        folder = self.temp / case

        def run(command, **kwargs):
            if command[0] == "charon":
                self.assertIn("--locked", command)
                self.assertIn("--offline", command)
                self.assertIn("--start-from=source::extract", command)
                fn = {"item_meta": {"is_local": True, "has_errors": False, "name": [
                    {"Ident": ["source", 0]}, {"Ident": ["extract", 0]}]},
                    "signature": {"inputs": ["u32"]}}
                llbc = {"has_errors": False, "translated": {"crate_name": source, "fun_decls": _function_slots([fn])}}
                (folder / "input.llbc").write_text(json.dumps(llbc))
            elif command[0] == "node":
                return subprocess.run(command, check=True, capture_output=True)
            else:
                if partial:
                    (folder / partial).touch()
                if js is not None:
                    (folder / "out.mjs").write_text(js)
                    (folder / "out.d.mts").write_text("export function extract(x: number): boolean;")
                    (folder / "exports.json").write_text(json.dumps(arities))
                stderr = reason if reason is not None else self.reason if status else ""
                return subprocess.CompletedProcess(command, status, stdout, stderr)

        return probe_crates.probe(run, "charon", folder, "source", ("extract",))

    def guarded(self, issue):
        folder = self.temp / issue
        pkg = "registry+https://registry.invalid/#demo@1.0.0"
        path = "demo::calc::score"
        calls = []

        def run(command, **kwargs):
            if command[0] == "charon":
                self.assertIn("--start-from=" + path, command)
                meta = {"is_local": True, "has_errors": False,
                        "name": [{"Ident": [part, 0]} for part in path.split("::")]}
                data = {"has_errors": False, "translated": {"crate_name": "demo", "fun_decls": _function_slots([
                    {"item_meta": meta, "signature": {"inputs": ["u32"]}}])}}
                (folder / "input.llbc").write_text(json.dumps(data))
            elif command[0] == "cargo":
                self.assertEqual(command[1:], ["metadata", "--locked", "--offline", "--format-version=1"])
                packages = [{"id": pkg, "name": "demo", "source": "registry+https://registry.invalid/"}]
                if issue == "path":
                    packages[0]["source"] = None
                if issue == "ambiguous":
                    packages *= 2
                return subprocess.CompletedProcess(command, 0, json.dumps({"packages": packages}))
            elif command[0] == "node":
                return subprocess.run(command, check=True, capture_output=True)
            elif "--cargo-roots" not in command:
                calls.append("raw")
                return subprocess.CompletedProcess(command, 1, "", self.reason)
            else:
                calls.append("cargo")
                self.assertEqual(command[1:], [
                    folder / "guarded.llbc", folder / "out.mjs", folder / "bindings.json",
                    "--cargo-roots", "charon", pkg, "--locked", "--offline", "--export-arities",
                    folder / "exports.json", "crate::calc::score"])
                original = (folder / "input.llbc").read_bytes()
                (folder / "guarded.llbc").write_bytes(original + (b" " if issue == "changed" else b""))
                if issue == "partial":
                    return subprocess.CompletedProcess(command, 1, "", self.reason)
                (folder / "out.mjs").write_text("export function score(x) {}")
                (folder / "out.d.mts").write_text("export function score(x: number): number;")
                reports = {"bool": '{"score":true}', "duplicate": '{"score":1,"score":1}'}
                (folder / "exports.json").write_text(reports.get(issue, '{"score":1}'))
                return subprocess.CompletedProcess(command, 0, "", "warning" if issue == "noisy" else "")

        result = probe_crates.probe(run, "charon", folder, "demo", ("calc::score",))
        self.assertEqual(calls, ["raw", "cargo"])
        return result

    def test_guarded_retry_requires_the_exact_extraction_and_arity_report(self):
        self.assertEqual(self.guarded("valid"), {"emission": "accepted", "node_check": "passed"})
        for issue in ("path", "ambiguous", "changed", "partial", "bool", "duplicate", "noisy"):
            with self.subTest(issue=issue), self.assertRaises(ValueError):
                self.guarded(issue)

    def test_normal_refusal_and_success(self):
        self.assertEqual(self.simulate("refused")["emission"], "refused")
        for index, reason in enumerate(sorted(probe_crates.REFUSALS)):
            with self.subTest(reason=reason):
                refusal = self.simulate(f"refused{index}", reason=reason)
                self.assertEqual(refusal, {"emission": "refused", "reason": reason.strip(), "node_check": None})
        js = """function $f1(x) { return x + 1; }
                export { $f1 as extract };
                throw new Error("the probe must not execute the module");"""
        result = self.simulate("accepted", status=0, js=js, arities={"extract": 1})
        self.assertEqual(result["node_check"], "passed")

    def test_check_actual_exports_independently_of_the_arity_report(self):
        for case, js in [
            ("missing", "export {};"),
            ("extra", "export function extract(x) {} export function extra() {}"),
            ("wrong_name", "export function wrong(x) {}"),
            ("wrong_arity", "export function extract() {}"),
            ("not_function", "export var extract;"),
            ("sidecar", 'import { addU32 } from "./scalar.mjs"; export function extract(x) {return addU32(x, 1)}'),
        ]:
            with self.subTest(case=case), self.assertRaises(subprocess.CalledProcessError):
                self.simulate(case, status=0, js=js, arities={"extract": 1})

    def test_broken_runs_are_not_refusals(self):
        for name, error, args in [
            ("extraction", ValueError, dict(source="other")),
            ("exit", AssertionError, dict(status=2)),
            ("crash", AssertionError, dict(status=-9)),
            ("partial", ValueError, dict(js="export {}")),
            ("published_js", ValueError, dict(partial="out.mjs")),
            ("published_types", ValueError, dict(partial="out.d.mts")),
            ("published_arities", ValueError, dict(partial="exports.json")),
            ("stdout", ValueError, dict(stdout="unexpected output")),
            ("parse", ValueError, dict(reason="LLBC emission failed: LLBC JSON: bad JSON\n")),
            ("prefixed", ValueError, dict(reason="LLBC emission failed: extract: backend failure\n")),
            ("unreviewed", ValueError, dict(reason="LLBC emission failed: unsupported operation\n")),
            ("extra", ValueError, dict(reason=self.reason + "unexpected diagnostic\n")),
            ("fatal", AssertionError, dict(reason=self.reason + "out of memory\n")),
            ("no_files", ValueError, dict(status=0)),
            ("wrong_export", ValueError, dict(status=0, js="export {}", arities={"other": 1})),
            ("extra_export", ValueError, dict(status=0, js="export function extract(x) {}",
                                               arities={"extract": 1, "other": 1})),
            ("bad_arity", ValueError, dict(status=0, js="export function extract(x) {}", arities={"extract": True})),
            ("bad_js", subprocess.CalledProcessError, dict(status=0, js="export {", arities={"extract": 1})),
        ]:
            with self.subTest(case=name), self.assertRaises(error):
                self.simulate(name, **args)


if __name__ == "__main__":
    unittest.main()
