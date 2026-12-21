"""Exercise the production Aeneas fixture scheduler without needing Lean."""
import contextlib
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

import certify_aeneas_units as harness

ROOT = Path(__file__).resolve().parents[1]


def reflected_certificate(request):
    _, ns, path, artifact, _, _, _, entry, _, _, include = request
    Path(path).write_text(
        'import JsCore.Reflect\nimport JsCoreParse\nimport AeneasJsCoreCheck\n'
        f'import {artifact}\n\nset_option maxRecDepth 100000\n\n'
        f'namespace {ns}\nopen JsCore\n\n-- Source.\n'
        'def javascript0 : String := ""\n\ndef characters0 : List Char := []\n\n'
        'theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl\n\n'
        '-- Independently read the browser artifact during elaboration.\n'
        f'theorem bytes_match0 : javascript0 = include_str "{include}" := by rfl\n\n'
        f'def modules : List (String × List Char) := [("{entry}", characters0)]\n\n'
        '/-- The program the shared JsCore parser reads from those bytes. -/\n'
        f'def program : Program := [("{entry}", jsCoreModule! javascript0)]\n\n'
        'theorem parses : parseProgramChars modules = some program :=\n  by check_js_parse\n'
        f'#print axioms {ns}.parses\n'
        f'theorem e0_{ns[1:]}_checks : AeneasJsCoreCheck.chkTop tab\n    args = true := by\n'
        '  decide_closed_kernel\n')


def fixture_proofs(root, env, folder, requests):
    for request in requests:
        reflected_certificate(request)


def parsed(ns):
    return f"'{ns}.parses' depends on axioms: [propext, Classical.choice, Quot.sound]\n"


class MutationBatchTests(unittest.TestCase):
    def exercise(self, fault=None, sizes=(2,)):
        edits = [f"edit {i}" for i in range(sum(sizes))]
        expected = []
        out = Path(self.enterContext(tempfile.TemporaryDirectory()))
        js = out / "pair.mjs"
        js.write_text("original")
        env = {"LEAN_PATH": str(out)}
        checks = harness.FixtureProofs()
        for fn in ("first", "second"):
            checks.positive(ROOT, env, out, f"Test.{fn}", fn, js)
            offset = 0
            for size in sizes:
                expected.append((f"G{fn}", edits[offset:offset + size]))
                offset += size
            for edit in edits:
                checks.mutation(ROOT, env, out, edit, fn, js, "original", edit)
        calls = []

        def generate(root, driver, folder, requests):
            for i, row in enumerate(requests):
                if i == 2 and fault == "include":
                    row[-1] = "different.mjs"
                reflected_certificate(row)
                proof = Path(row[2])
                text = Path(row[-2]).read_text()
                source = proof.read_text().replace('String := ""', f'String := "{text}"').replace(
                    "List Char := []", f"List Char := {list(text)!r}")
                if fault == "other-export":
                    source = source.replace("e0_first_checks", "e0_other_checks")
                if i == 2 and fault == "claim":
                    source = source.replace("chkTop tab", "chkTop unrelated")
                proof.write_text(source)
                if i == 2 and fault == "imports":
                    proof.write_text("import Different\n" + proof.read_text())

        def kernel(source, folder, proof, *, module=None):
            self.assertEqual(source, env)
            self.assertIsNone(module)
            calls.append(proof.stem)
            if folder == out:
                fn = proof.stem[1:]
                output = parsed(proof.stem) + f"'{proof.stem}.e0_{fn}_agrees' depends on axioms: [propext]\n"
                return subprocess.CompletedProcess([], 0, output, "")
            self.assertEqual(proof.stem, "CheckMutations")
            paths = list(map(Path, json.loads((folder / "proofs.json").read_text())))
            namespace, changes = expected.pop(0)
            self.assertEqual([p.stem for p in paths], [namespace] * len(changes))
            self.assertEqual([p.with_name(js.name).read_text() for p in paths], changes)
            if fault == "stale":
                paths[1].with_name(js.name).write_text("stale")
            rows = []
            for i, path in enumerate(paths):
                line = len(path.read_text().splitlines())
                origin = paths[0] if fault == "site" else path
                output = "" if fault == "parser" and i else parsed(path.stem)
                if fault == "coded" and i:
                    output += f"{path}:9:7: error(lean.unknownIdentifier): Unknown identifier fromFirstMember\n"
                column = 7 if fault == "column" and i else 2
                if not (fault == "accepted" and i):
                    output += (f"{origin}:{line}:{column}: error: (kernel) application type mismatch\n"
                               "  id (Eq.refl true)\nargument has type\n  true = true\n"
                               "but function has type\n  decide (AeneasJsCoreCheck.chkTop tab args = true) = true\n")
                rows.append(f"VETCH_BEGIN_{i}\n{output}VETCH_END_{i}\n")
            output = {"missing": rows[0], "reordered": rows[1] + rows[0],
                      "duplicate": rows[0] * 2 + rows[1], "extra": "".join(rows) + "error\n"}.get(fault, "".join(rows))
            return subprocess.CompletedProcess([], -9 if fault == "signal" else 1, output,
                                               "error" if fault == "stderr" else "")

        with patch.object(harness, "generate_reflected", generate), patch.object(harness, "kernel", kernel), \
                contextlib.redirect_stdout(io.StringIO()):
            checks.verify(ROOT, out, out, batch_mutations=True)
        batch = ["CheckMutations"] * len(sizes)
        self.assertEqual(calls, ["Gfirst", *batch, "Gsecond", *batch])
        self.assertFalse(expected)

    def test_only_same_export_edits_share_imports(self):
        self.exercise()

    def test_split_long_edit_lists_without_changing_order(self):
        self.exercise(sizes=(5, 2))
        for paths in ([Path("a")] * 2, [Path(str(i)) for i in range(6)]):
            with self.assertRaisesRegex(AssertionError, "bounded batch of distinct"):
                harness.check_mutation_batch({}, paths)

    def test_every_edit_still_requires_its_own_refusal(self):
        faults = {"accepted": "not a semantic rejection", "stale": "wrong edited bytes",
                  "site": "unexpected proof failure site", "column": "unexpected proof failure column",
                  "coded": "unexpected certificate errors", "other-export": "expected a kernel refutation",
                  "parser": "missing parser proof",
                  "signal": "mutation batch failed", "stderr": "mutation batch failed",
                  "extra": "unexpected mutation batch output"}
        for fault in ("claim", "include", "imports"):
            faults[fault] = "mutation changed the verified certificate"
        for fault in ("missing", "duplicate", "reordered"):
            faults[fault] = "missing or reordered kernel diagnostics"
        for fault, reason in faults.items():
            with self.subTest(fault=fault), self.assertRaisesRegex(AssertionError, reason):
                self.exercise(fault)


class ReflectedFixtureTests(unittest.TestCase):
    def exercise(self, fault=None):
        out = Path(self.enterContext(tempfile.TemporaryDirectory()))
        js = out / "pair.mjs"
        js.write_text("original")
        checks = harness.FixtureProofs()
        for fn in ("first", "second"):
            checks.positive(ROOT, {}, out, f"Test.{fn}", fn, js)
            checks.mutation(ROOT, {}, out, "edit", fn, js, "original", f"edit {fn}", require_translation=True)
        if fault == "stale":
            (out / "Gsecond.lean").touch()
        called = []

        def run(command, env, check):
            self.assertFalse(check)
            if "--run" in command:
                self.assertTrue(env["LEAN_PATH"].startswith(f"{out}:"))
                self.assertNotEqual(fault, "stale")
                self.assertEqual(command[-2], "--batch")
                rows = json.loads(command[-1].read_text())
                self.assertEqual([row[1] for row in rows], ["Gfirst", "Gfirst", "Gsecond", "Gsecond"])
                self.assertEqual(len({row[2] for row in rows}), 4)
                for index, row in enumerate(rows):
                    fn = row[1][1:]
                    path = Path(row[9])
                    self.assertEqual(row[0], "--reflected-kernel")
                    self.assertEqual(row[3:7], [f"{fn}Artifact", str(out / f"{fn}Artifact.lean"),
                                                 str(out / f"{fn}.json"), str(out / f"{fn}.manifest.json")])
                    self.assertEqual(row[7:], [js.name, js.name, str(path), js.name])
                    self.assertEqual(Path(row[2]), path.with_name(f"G{fn}.lean"))
                    self.assertEqual(path.read_text(), f"edit {fn}" if index % 2 else "original")
                    if index == 3 and fault == "missing":
                        continue
                    if index == 3 and fault == "include":
                        row[-1] = "other.mjs"
                    if index == 3 and fault == "artifact":
                        row[3] = "otherArtifact"
                    reflected_certificate(row)
                order = reversed(rows) if fault == "reordered" else rows
                marker = "".join(f"Aeneas exports certified: 1 ({row[1][1:]}); not certified: 0.\n"
                                 for row in order)
                return subprocess.CompletedProcess(command, int(fault == "exit"), marker, "")
            proof = command[-1]
            called.append(proof)
            positive = proof.parent == out
            fn = proof.stem[1:]
            output = parsed(proof.stem)
            if fault == ("positive-parser" if positive else "negative-parser"):
                output = ""
            if positive:
                output += f"'{proof.stem}.e0_{fn}_agrees' depends on axioms: [propext]\n"
            else:
                line = len(proof.read_text().splitlines())
                output += (f"{proof}:{line}:2: error: (kernel) application type mismatch\n"
                           "  id (Eq.refl true)\nargument has type\n  true = true\n"
                           "but function has type\n  decide (AeneasJsCoreCheck.chkTop tab args = true) = true\n")
            return subprocess.CompletedProcess(command, 0 if positive or fault == "accepted" else 1, output, "")

        with patch.object(harness, "run", run), contextlib.redirect_stdout(io.StringIO()):
            checks.verify(ROOT, out, out)
        self.assertEqual([p.stem for p in called], ["Gfirst", "Gfirst", "Gsecond", "Gsecond"])
        self.assertEqual([p.exists() for p in called], [True, False, True, False])
        self.assertEqual(js.read_text(), "original")

    def test_one_generator_and_independent_bound_kernel_checks(self):
        self.exercise()
        faults = {"stale": "certificate already exists", "include": "missing reflected byte binding",
                  "artifact": "missing reflected byte binding",
                  "positive-parser": "missing parser proof", "negative-parser": "missing parser proof",
                  "accepted": "not a semantic rejection"}
        for fault in ("missing", "reordered", "exit"):
            faults[fault] = "fixture certificate generation failed"
        for fault, reason in faults.items():
            with self.subTest(fault=fault), self.assertRaisesRegex(AssertionError, reason):
                self.exercise(fault)


class TraitMutationTests(unittest.TestCase):
    def test_each_subtraction_change_runs_once(self):
        text = "const $v4 = $v2 - $v1; if ($v4 < 0) {}"
        for group, fn, label in (("U8Ops", "sub_u8", "u8 subtraction made addition"),
                                 ("Closures", "chained", "subtract made add")):
            self.assertEqual(list(harness.default_edits(group, fn, text)), [(label, "const $v4 = $v2 + $v1; if ($v4 > 0xffffffff) {}")])

    def test_all_exports_require_evidence_of_agreement(self):
        marker = "'Gkeep.e0_keep_agrees' depends on axioms: [propext]"
        for stdout, stderr in [("", ""), (marker.replace("keep", "other"), ""),
                               (marker.replace("propext", "sorryAx"), ""), (marker, "unexpected")]:
            result = subprocess.CompletedProcess([], 0, stdout, stderr)
            with self.subTest(stdout=stdout, stderr=stderr), patch.object(harness, "driver"), \
                    patch.object(harness, "kernel", return_value=result):
                with self.assertRaisesRegex(AssertionError, "incomplete source-bound"):
                    harness.certify(ROOT, {}, ROOT, "fixture", "keep", Path("keep.mjs"))

    def test_default_export_requires_at_least_one_active_mutation(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            (out / "DefaultGenerics").mkdir()
            fixture = ("DefaultGenerics", "tools/generics.rs", "generics", "GenericsModel", ["sides_total"])

            def emit(command, *args):
                if command[0] == "emitter":
                    # Simulate an unrecognised shape with no operation to mutate.
                    command[2].write_text("function $f($x) { return $x; }")

            with patch.object(harness, "prepare", return_value=(None, {})), \
                    patch.object(harness, "run", emit), patch.object(harness, "certify"), \
                    patch.object(harness, "refuted") as refuse:
                with self.assertRaisesRegex(AssertionError, "DefaultGenerics.sides_total: no active"):
                    harness.certify_fixture(ROOT, out, out, "compact", "emitter", {}, out, fixture)
                refuse.assert_not_called()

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


class ExportBatchTests(unittest.TestCase):
    success = {"exit_code": 0, "error": ""}

    def exercise(self, *, entries=(), code=0, stdout="", stderr="", missing=False, singleton=False,
                 module="Test", report_fault=None):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            names = ["first"] if singleton else ["first", "last"]
            out = out / 'temp " Ω #eval'
            out.mkdir()
            requests = [[module, f"TestSource.{fn}", out / f"{fn}.json", out / f"{fn}Artifact.lean",
                         f"{fn}.json", "--closed-calls", "--source-target64", out / "target.json",
                         out / "Test.llbc", out / "Test.lean"] for fn in names]

            def invoke(command, **options):
                self.assertEqual(command[:5], ["lean", "-j1", "-M8192", "-DElab.async=false", "-DwarningAsError=true"])
                script = Path(command[-1])
                self.assertEqual(command[5], f"--root={script.parent}")
                self.assertEqual(options["env"]["LEAN_PATH"], directory)
                text = script.read_text(encoding="utf-8")
                self.assertIn("import " + ".".join(f"«{part}»" for part in module.split(".")), text)
                self.assertIn("AeneasExport.fromEnvironment env request", text)
                self.assertNotIn("TestSource.first", text)
                self.assertNotIn(directory, text)
                args = [[str(a) for a in request] for request in requests]
                self.assertEqual(json.loads(script.with_name("requests.json").read_text()), args)
                report = script.with_name("report.json")
                self.assertFalse(report.exists())
                if report_fault != "missing":
                    report.write_text("{" if report_fault == "invalid" else json.dumps(entries))
                for request in requests:
                    for path in request[2:4]:
                        if not missing or path != requests[-1][3]:
                            path.touch()
                return subprocess.CompletedProcess(command, code, stdout, stderr)

            with patch.object(subprocess, "run", side_effect=invoke) as call:
                harness.export_trees(ROOT, {"LEAN_PATH": directory}, requests)
                call.assert_called_once()

    def test_one_process_per_source_module(self):
        self.exercise(entries=[self.success, self.success])
        self.exercise(singleton=True, entries=[self.success])
        self.exercise(module="Foo_1.Bar2", entries=[self.success, self.success])

    def test_import_name_is_checked_before_running_lean(self):
        with patch.object(harness, "run") as launch:
            for name in ("", ".Foo", "Foo.", "Foo..Bar", "1Test", "Test.2nd", "Foo/Bar", "Foo--",
                         "Foo\nimport Other", "Foo;#eval", "Foo.", "Foo ", 'Foo"', "a»", "Fóo", None):
                request = [name, "Foo.f", "a.json", "a.lean", "a.json"]
                with self.subTest(name=name), self.assertRaisesRegex(AssertionError, "source module"):
                    harness.export_trees(ROOT, {}, [request])
            launch.assert_not_called()

    def test_singleton_needs_a_valid_report(self):
        for fault in ("missing", "invalid"):
            with self.subTest(fault=fault), self.assertRaisesRegex(AssertionError, "batch report"):
                self.exercise(singleton=True, report_fault=fault)
        with self.assertRaisesRegex(AssertionError, "TestSource.first export failed"):
            self.exercise(singleton=True, entries=[{"exit_code": 1, "error": "refused"}])
        with self.assertRaisesRegex(AssertionError, "TestSource.last export failed"):
            self.exercise(entries=[self.success, {"exit_code": 1, "error": "refused"}])

    def test_mixed_source_modes_keep_independent_certificate_checks(self):
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            driver = out / "driver"
            (out / "Moves.lean").write_text("module")
            (out / "Moves.llbc").write_text(json.dumps({"translated": {
                "target_information": [{"key": 0, "value": {"target_pointer_size": 8}}],
                "type_decls": [],
            }}))
            checked = []

            def invoke(command, env):
                if Path(command[-1]).name == "ExportBatch.lean":
                    first, second = json.loads(command[-1].with_name("requests.json").read_text())
                    self.assertEqual(first[1], "MoveSource.keep")
                    self.assertEqual(first[5:7], ["--closed-calls", "--source-target64"])
                    self.assertEqual(second[1], "MoveSource.plus")
                    self.assertEqual(second[5:], ["--closed-calls"])
                    for request in (first, second):
                        Path(request[2]).write_text('{"functions":[{"parameters":[],"result":"u32"}]}')
                        Path(request[3]).touch()
                    command[-1].with_name("report.json").write_text(json.dumps([self.success, self.success]))
                elif "-o" in command and command[-1].name.endswith("Artifact.lean"):
                    checked.append(command[-1].name)
                return subprocess.CompletedProcess(command, 0, "", "")

            with patch.object(harness, "run", invoke):
                _, env = harness.prepare(ROOT, out, {}, driver, out, "Moves", "tools/aeneas_text_moves.rs",
                                         "moves", "MoveSource", ["keep", "plus"])
            self.assertTrue(env["LEAN_PATH"].startswith(f"{driver}:{out}:"))
            self.assertEqual(checked, ["keepArtifact.lean", "plusArtifact.lean"])
            keep, plus = [json.loads((out / f"{fn}.manifest.json").read_text()) for fn in ("keep", "plus")]
            self.assertEqual(keep["boundary"], "checked_rust_text")
            self.assertIn("source_artifacts", keep)
            self.assertEqual(plus["boundary"], "checked_rust_scalars")
            self.assertNotIn("source_artifacts", plus)

    def test_reject_bad_batch_or_missing_outputs(self):
        valid = [self.success, self.success]
        for entries in [None, [], {}, valid[:1], valid + valid, [self.success, None],
                        [self.success, {"exit_code": 1, "error": "refused"}],
                        [self.success, {"exit_code": False, "error": ""}],
                        [self.success, dict(self.success, extra=0)]]:
            with self.subTest(entries=entries), self.assertRaisesRegex(AssertionError, "report|export failed"):
                self.exercise(entries=entries)
        for changes in ({"code": -9}, {"stderr": "noise"}, {"stdout": "noise"}, {"missing": True},
                        {"singleton": True, "missing": True}):
            with self.subTest(changes=changes), self.assertRaisesRegex(AssertionError, "failed|output"):
                self.exercise(entries=valid[:1] if changes.get("singleton") else valid, **changes)

    def test_reject_bad_requests_before_launch(self):
        with tempfile.TemporaryDirectory() as directory, patch.object(harness, "run") as launch:
            out = Path(directory)
            first = ["Example", "Test.first", out / "a.json", out / "a.lean", "a.json"]
            other = ["Other", "Test.last", out / "b.json", out / "b.lean", "b.json"]
            for requests in ([], [first] * 257, [first, other], [first, first]):
                with self.assertRaisesRegex(AssertionError, "one source module|duplicate"):
                    harness.export_trees(ROOT, {}, requests)
            with self.assertRaisesRegex(AssertionError, "one source module"):
                harness.export_trees(ROOT, {}, [[]])
            alias = ["Example", "Test.last", out / "sub" / ".." / "a.json", out / "b.lean", "b.json"]
            with self.assertRaisesRegex(AssertionError, "duplicate"):
                harness.export_trees(ROOT, {}, [first, alias])
            first[3].touch()
            with self.assertRaisesRegex(AssertionError, "already exists"):
                harness.export_trees(ROOT, {}, [first])
            launch.assert_not_called()


class PreflightTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = self.base / "units"
        self.group = harness.certificate_preflight.Group(harness.BYTE_MUTATIONS)
        self.output = self.enterContext(contextlib.redirect_stdout(io.StringIO()))

    def run_cli(self, results="ok\nparse\nmismatch\nguard\n", *, driver=None):
        args = ["fixtures", str(ROOT), "bundle", str(self.root), "compact", "llbc",
                "--preflight", *(["--lake-driver", str(driver)] if driver else []), "--only", "Iterators.parity_code"]
        source = ('function $u_checkU32($x) { return $x; }\n'
                  'function $u_checkedRemU32($x, $y) { return $x % $y; }\n'
                  'const $n = 2; const $b = $u_checkedRemU32($x, $n); if ($b) { return $n; }')
        invoked = []

        def prepare(*positional, **kwargs):
            self.assertTrue(kwargs["preflight"])
            self.assertEqual(kwargs["start_from"], "parity_code")
            folder = positional[4]
            folder.mkdir(parents=True)
            return folder / "Iterators.llbc", {}

        def run(command, env=None):
            if command[0] == Path("llbc"):
                command[2].write_text(source)
                return
            self.assertEqual(command[0], "lean")
            invoked.append(command)
            if "--preflight" in command:
                row, = json.loads(command[-1].read_text())
                self.assertEqual(row[0], "Model0")
                self.assertEqual(row[2], "parity_codeArtifact")
                self.assertEqual(row[-3], "parity_code.mjs")
                Path(row[1]).write_text("def Model0.probe := fun _ _ => \"ok\"\n")
                return subprocess.CompletedProcess(command, 0, "", "")
            self.assertEqual(command[-2].name, "Preflight.lean")
            imports = re.findall(r"^import (\S+)$", command[-2].read_text(), re.M)
            self.assertEqual(set(imports), {"JsCoreParse", "AeneasJsCoreCheck", "Lean.Data.Json"})
            checks = json.loads(command[-1].read_text())
            self.assertEqual(len(checks), 6)
            self.assertEqual([c["model"] for c in checks], [0] * 6)
            texts = [Path(c["path"]).read_text() for c in checks]
            self.assertEqual(len(set(texts)), 6)
            self.assertEqual(texts[0], source)
            self.assertEqual(texts[1].count("function $u_checkedRemU32("), 2)
            return subprocess.CompletedProcess(command, 0, results, "")

        with patch.dict(os.environ, {"VETCH_AENEAS_FIXTURE_WORKERS": "1"}), patch.object(sys, "argv", args), \
                patch.object(harness, "run", run), patch.object(harness, "stage_driver") as stage, \
                patch.object(harness, "prepare", prepare), patch.object(harness, "certify") as certify, \
                patch.object(harness, "refuted") as refute, patch.object(harness, "kernel") as kernel:
            harness.main()
        self.assertEqual(stage.call_count, int(driver is None))
        for step in (kernel, certify, refute):
            step.assert_not_called()
        self.assertEqual(len(invoked), 2)
        self.assertFalse(any(self.root.rglob("G*.lean")))
        self.assertFalse(any(self.root.rglob("*.olean")))

    def test_diagnostics_only_consume_fresh_inputs_and_all_controls(self):
        self.run_cli("ok\nparse\nmismatch\nmismatch\nsymbolic\nmismatch\n")
        self.assertIn("Preflight passed for 1 exports and 5 edits or controls", self.output.getvalue())
        self.assertNotIn("exports certified", self.output.getvalue())

    def test_only_preflight_can_use_the_rehashed_lake_driver(self):
        stale, current = self.base / "old", self.base / "new"
        stale.mkdir()
        current.mkdir()
        driver = current / "ValidateAeneasJsMain.olean"
        (stale / driver.name).touch()
        with patch.dict(os.environ, LEAN_PATH=str(current)):
            with self.assertRaisesRegex(SystemExit, "expected preflight driver"):
                self.run_cli(driver=driver)
        driver.touch()
        with patch.dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (stale, current)))):
            with self.assertRaisesRegex(SystemExit, "expected preflight driver"):
                self.run_cli(driver=driver)
        with patch.dict(os.environ, LEAN_PATH=str(current), VETCH_AENEAS_FIXTURE_MANIFEST=""):
            with self.assertRaisesRegex(SystemExit, "cannot produce a certification manifest"):
                self.run_cli(driver=driver)
        with patch.dict(os.environ, LEAN_PATH=str(current)):
            self.run_cli("ok\nparse\nmismatch\nmismatch\nsymbolic\nmismatch\n", driver=driver)
            argv = ["fixtures", str(ROOT), "bundle", str(self.root), "compact", "llbc",
                    "--lake-driver", str(driver)]
            with patch.object(sys, "argv", argv), self.assertRaises(SystemExit):
                harness.main()

    def test_optional_imports_do_not_leak_into_the_next_generated_batch(self):
        js = self.base / "b.mjs"
        js.write_text("module")
        self.group.positive(ROOT, {}, self.base, "B.b", "b", js)
        observed = []

        def run(command, env):
            if "--preflight" in command:
                row, = json.loads(command[-1].read_text())
                Path(row[1]).write_text('def Model0.probe := fun _ _ => "ok"\n')
                return subprocess.CompletedProcess(command, 0, "", "")
            observed.append(re.findall(r"^import (\S+)$", command[-2].read_text(), re.M))
            return subprocess.CompletedProcess(command, 0, "ok\n", "")

        for names in (["TextMaps", "Moves.keep", "TextMaps.replace"], ["Moves.plus"]):
            selected = harness.selected_fixtures(names)
            harness.certificate_preflight.evaluate(ROOT, self.base, [self.group], run,
                                                   imports=harness.preflight_imports(selected))
        core = ["JsCoreParse", "AeneasJsCoreCheck", "Lean.Data.Json"]
        self.assertCountEqual(observed[0], [*core, "AeneasJsCoreMaps", "JsCoreText"])
        self.assertCountEqual(observed[1], core)

    def test_no_verdict_manifest_even_for_an_empty_environment_value(self):
        for name in ("", str(self.base / "manifest.json")):
            with self.subTest(name=name), patch.dict(os.environ, {"VETCH_AENEAS_FIXTURE_MANIFEST": name}), \
                    patch.object(harness, "stage_driver") as stage:
                with self.assertRaisesRegex(SystemExit, "cannot produce a certification manifest"):
                    self.run_cli()
                stage.assert_not_called()
        self.assertFalse((self.base / "manifest.json").exists())
        self.assertFalse(self.root.exists())

    def test_missing_result_parser_failure_and_surviving_edit_are_distinct(self):
        cases = [("original", {"ok"}), ("malformed", {"parse"}), ("semantic", {"symbolic", "mismatch"})]
        for output in ["ok\nparse\n", "ok\nparse\nok\n", "ok\nparse\nparse\n",
                       "ok\nparse\nmismatch\nextra\n", "ok\nmismatch\nmismatch\n"]:
            with self.subTest(output=output), self.assertRaisesRegex(AssertionError, "preflight|Preflight"):
                harness.certificate_preflight.check_results(cases, output)

    def test_boundary_controls_require_the_expected_reason(self):
        js = self.base / "b.mjs"
        js.write_text("original")
        self.group.positive(ROOT, {}, self.base, "B.b", "b", js)
        for name, kwargs, expected in [
            (next(iter(harness.BYTE_MUTATIONS)), {"literal": True}, "guard"),
            ("record", {"field": True}, "record"), ("move", {"move": True}, "move"),
        ]:
            self.group.mutation(ROOT, {}, self.base, name, "b", js, "original", "changed", **kwargs)
            self.assertEqual(self.group.models[0].cases[-1][-1], {expected})
        self.group.equivalent("b", js, "equivalent")
        self.assertEqual(self.group.models[0].cases[-1][-1], {"ok"})
        with self.assertRaisesRegex(AssertionError, "stale or unchanged"):
            self.group.mutation(ROOT, {}, self.base, "bad", "b", js, "original", "original")


class AeneasFixtureSchedulerTests(unittest.TestCase):
    def run_scheduler(self, workers, selection=(), failure=None, missing=False, missing_driver=False):
        groups = {selector.partition(".")[0] for selector in selection}
        failures = {failure} if isinstance(failure, str) else set(failure or ())
        first_two = threading.Barrier(1 if len(groups) == 1 else 2)
        counter = 0
        lock = threading.Lock()
        with tempfile.TemporaryDirectory() as directory:
            out = Path(directory)
            manifest = out / "manifest.json"

            staged = []

            def compile_driver(command):
                module = command[-2]
                self.assertEqual(command, ["lean", "-DwarningAsError=true", f"--root={ROOT / 'proof'}",
                                           "-o", module, ROOT / "proof/ValidateAeneasJsMain.lean"])
                self.assertEqual(module.name, "ValidateAeneasJsMain.olean")
                self.assertFalse(module.exists())
                if not missing_driver:
                    module.touch()
                staged.append(module)
                return subprocess.CompletedProcess(command, 0, "", "")

            def fixture(root, bundle, target, emitter, default_emitter, env, driver_dir, case, *, registry=None):
                nonlocal counter
                self.assertEqual(callable(registry), case[1] is None)
                self.assertEqual(staged, [Path(driver_dir) / "ValidateAeneasJsMain.olean"])
                self.assertTrue(staged[0].is_file())
                name, _, _, _, exports, *_ = case
                (target / name).mkdir()
                with lock:
                    index = counter
                    counter += 1
                if workers == 2 and index < 2:
                    first_two.wait(timeout=5)
                if name in failures:
                    raise RuntimeError("unexpected runner failure")
                exports = list(exports)
                return {"fixture": name, "exports": exports[:-1] if missing else exports,
                        "mutations": [[fn, "test refusal"] for fn in exports]}

            args = ["scheduler", str(ROOT), directory, directory, "compact", "default"]
            if selection:
                args.extend(["--only", ",".join(selection)])
            with patch.dict(os.environ, {"VETCH_AENEAS_FIXTURE_WORKERS": str(workers),
                                         "VETCH_AENEAS_FIXTURE_MANIFEST": str(manifest)}), \
                    patch.object(sys, "argv", args), patch.object(harness, "run", compile_driver), \
                    patch.object(harness, "certify_fixture", fixture), \
                    contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as errors:
                if failure or missing or missing_driver:
                    expected = ExceptionGroup if len(failures) > 1 else RuntimeError if failure else AssertionError
                    with self.assertRaises(expected) as caught:
                        harness.main()
                    self.assertFalse(manifest.exists())
                    if failure:
                        self.assertEqual(counter, len(groups or harness.GROUPS))
                        self.assertIn("Rerun: python3", errors.getvalue())
                        if len(failures) > 1:
                            self.assertEqual(len(caught.exception.exceptions), len(failures))
                        self.errors = errors.getvalue()
                    if missing_driver:
                        self.assertEqual(counter, 0)
                else:
                    harness.main()
            self.assertEqual(len(staged), 1)
            self.assertFalse(staged[0].parent.exists())
            return manifest.read_bytes() if manifest.exists() else None

    def test_serial_parallel_manifest_parity_and_complete_fixture_inventory(self):
        serial = self.run_scheduler(1)
        self.assertEqual(serial, self.run_scheduler(2))
        expected = [(f[0], list(f[4])) for default in (False, True)
                    for f in harness.GROUPS if (f[0] in harness.DEFAULT_GROUPS) == default]
        actual = [(r["fixture"], r["exports"]) for r in json.loads(serial)]
        self.assertEqual(actual, expected)

    def test_fixture_selection(self):
        names = tuple(f[0] for f in harness.FIXTURES[:2])
        self.assertEqual({f["fixture"] for f in json.loads(self.run_scheduler(2, selection=names))},
                         set(names))

    def test_export_selectors_preserve_order_flags_and_whole_fixtures(self):
        selectors = ["ConstItems.capped", "VecMacro.empty", "Moves.minus", "Branching.equal_bool",
                     "Moves.keep", "VecMacro.list", "Branching", "Moves.minus", "Branching"]
        full = {f[0]: f for f in harness.GROUPS}
        all_exports = [f"{name}.{fn}" for name, fixture in full.items() for fn in fixture[4]]
        expected = [("Moves", ["keep", "minus"]), ("Branching", full["Branching"][4]),
                    ("VecMacro", ["list", "empty"]), ("ConstItems", ["capped"])]
        for fixture, (name, exports) in zip(harness.selected_fixtures(selectors), expected, strict=True):
            self.assertEqual(fixture, (*full[name][:4], exports, *full[name][5:]))
        serial = self.run_scheduler(1, selectors)
        self.assertEqual(serial, self.run_scheduler(2, selectors[::-1]))
        self.assertEqual([(row["fixture"], row["exports"]) for row in json.loads(serial)], expected)
        self.assertEqual(harness.selected_fixtures([]), harness.selected_fixtures(list(full)))
        self.assertEqual(harness.selected_fixtures(all_exports[::-1]), harness.selected_fixtures(None))
        self.assertEqual(json.loads(self.run_scheduler(2, ["Moves.keep"]))[0]["exports"], ["keep"])

    def test_unknown_selector_fails_before_any_build_even_with_whole_fixture(self):
        args = ["scheduler", str(ROOT), "bundle", "out", "compact", "default", "--only"]
        for invalid in ("Missing", "Moves.list", "Moves.", "Moves.keep.extra", "", "VecMacro.unknown"):
            with self.subTest(invalid=invalid), patch.object(harness, "run") as launch, \
                    patch.object(sys, "argv", [*args, f"Moves,VecMacro.list,{invalid}"]):
                with self.assertRaisesRegex(SystemExit, "unknown fixtures or exports") as error:
                    harness.main()
                self.assertIn(invalid or "<empty>", str(error.exception))
                launch.assert_not_called()
        with self.assertRaisesRegex(SystemExit, "Missing, Moves.wrong"):
            harness.selected_fixtures(["Moves.wrong", "Moves", "Missing"])

    def test_selecting_one_export_keeps_the_original_source_granularity(self):
        out = Path("out")
        for selector, start in (("Moves.plus", None), ("VecMacro.list", None),
                                ("ConstItems.capped", "capped")):
            with self.subTest(selector=selector), patch.object(
                    harness, "prepare", side_effect=RuntimeError("stop at extraction")) as prepare:
                fixture, = harness.selected_fixtures([selector])
                name, fn = selector.split(".")
                with self.assertRaisesRegex(RuntimeError, "stop at extraction"):
                    harness.certify_fixture(ROOT, "bundle", out, "compact", "default", {},
                                            "driver", fixture)
                folder = out / name / fn if start else out / name
                prepare.assert_called_once_with(ROOT, "bundle", {}, "driver", folder, *fixture,
                                                start_from=start, preflight=False)

    def test_worker_failure_and_missing_export_do_not_publish_manifest(self):
        self.run_scheduler(2, failure=harness.FIXTURES[0][0])
        self.run_scheduler(2, missing=True)
        self.run_scheduler(2, missing_driver=True)

    def test_all_failed_groups_report_one_targeted_rerun_in_both_modes(self):
        for workers in (1, 2):
            with self.subTest(workers=workers):
                self.run_scheduler(workers, ["Moves.keep", "Moves.keep", "Branching", "Branching.equal_bool",
                                             "CheckedAdd"], failure={"Moves", "Branching"})
                self.assertEqual(self.errors.count("Rerun:"), 1)
                self.assertTrue(self.errors.strip().endswith("--fixture Moves.keep --fixture Branching"))
