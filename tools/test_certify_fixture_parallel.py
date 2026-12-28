"""Exercise the production Aeneas fixture scheduler without needing Lean."""
import contextlib
from hashlib import sha256
import io
import json
import os
from pathlib import Path
from textwrap import indent
import re
import subprocess
import sys
import tempfile
import threading
import unittest
from unittest.mock import patch

import certify_aeneas_units as harness
import check_signed_remainder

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


class U64ConversionTests(unittest.TestCase):
    word = 'if ($x > 0xffffffff) { throw new RangeError("Expected a Rust u32"); }'
    byte = 'if ($x > 255) { throw new RangeError("Expected a Rust u8"); }'
    long = 'if ($x > 18446744073709551615n) { throw new RangeError("Expected a Rust u64"); }'
    narrow = ('if (typeof $x === "bigint") { const $r = $x % 256n; return Number($r); } '
              'else {} return $x % 256;')

    def check_edits(self, name, source, *labels):
        edits = dict(harness.default_edits("U64Ops", name, source))
        self.assertEqual(set(edits), set(labels))
        self.assertEqual(len(set(edits.values())), len(labels))
        for label, changed in edits.items():
            with self.subTest(name=name, edit=label):
                self.assertNotEqual(source, changed)
                with self.assertRaisesRegex(AssertionError, "expected one target"):
                    harness.default_edits("U64Ops", name, source + source)
        return edits

    def test_widening_cast_and_from_use_the_same_checked_bodies(self):
        self.assertEqual(len(harness.U64_CONVERSIONS), 7)
        for name in ("byte_to_u64", "byte_from", "word_to_u64", "word_from"):
            guard = self.byte if name.startswith("byte") else self.word
            operand = "zero extended instead of operand"
            edits = self.check_edits(name, guard + "return BigInt($x);",
                                     "u8 guard widened" if name.startswith("byte") else "u32 guard widened",
                                     operand)
            self.assertEqual(edits[operand], guard + "return BigInt(0);")
            self.assertIn(operand, harness.U64_CORRESPONDENCE)

    def test_narrowing_swaps_both_arithmetic_paths(self):
        narrow = self.narrow
        wide = narrow.replace("256", "4294967296")
        for name, old, changed in [("u64_to_byte", narrow, wide), ("u64_to_word", wide, narrow)]:
            edits = self.check_edits(name, self.long + old,
                                     "u64 guard widened", "narrowing width changed", "BigInt remainder returned")
            self.assertEqual(edits["narrowing width changed"], self.long + changed)
            self.assertEqual(edits["BigInt remainder returned"], self.long + old.replace("Number($r)", "$r"))
        with self.assertRaisesRegex(AssertionError, "narrowing width"):
            harness.default_edits("U64Ops", "u64_to_byte", self.long + narrow.replace("256n", "255n"))

    def test_upper_product_needs_activity_in_both_operands_and_the_shift(self):
        text = (self.word + self.narrow.replace("256", "4294967296") +
                "const $m = $abc_checkedMulU64($a, $b); const $k = 32n;")
        edits = self.check_edits("upper_product", text, "u32 guard widened", "narrowing width changed",
                                 "upper product changed to square", "upper product shifted by 31")
        self.assertEqual(edits["upper product changed to square"], text.replace("$a, $b", "$a, $a"))
        self.assertEqual(edits["upper product shifted by 31"], text.replace("32n", "31n"))
        self.assertLessEqual(edits.keys() - {"u32 guard widened"}, harness.U64_CORRESPONDENCE)
        with self.assertRaisesRegex(AssertionError, "square"):
            harness.default_edits("U64Ops", "upper_product", text.replace("$a, $b", "$a, $a"))


class CheckedU64MulTests(unittest.TestCase):
    text = ('const $s = $a * $b; if ($s > 18446744073709551615n) { throw new Error("Rust panic"); } '
            'if ($x > 18446744073709551615n) { throw new RangeError("Expected a Rust u64"); }')

    def test_checked_product_needs_both_guards_and_operation(self):
        def edits(text):
            return dict(harness.default_edits("U64Ops", "mul_u64", text))

        controls = {
            "u64 product made sum": self.text.replace(" * ", " + "),
            "u64 product bound widened": self.text.replace("18446744073709551615n", "18446744073709551616n", 1),
            "u64 guard widened": self.text.replace("615n) { throw new Range", "616n) { throw new Range"),
        }
        self.assertEqual(edits(self.text), controls)
        for label, changed in controls.items():
            with self.subTest(label=label), self.assertRaisesRegex(AssertionError, label):
                edits(changed)

    def test_shared_u64_operations_require_correspondence_failures(self):
        guard = 'if ($x > 18446744073709551615n) { throw new RangeError("Expected a Rust u64"); }'
        cases = [
            ("mul_u64", self.text, "u64 product made sum", " * ", " + "),
            ("wrapping_mul_u64", "const $s = $a * $b % 18446744073709551616n; " + guard,
             "u64 wrapping product uses left twice", "$b", "$a"),
            ("xor_u64", "const $s = $a ^ $b; " + guard, "u64 xor uses left twice", "$b", "$a"),
        ]
        self.assertIn("U64Ops", harness.DEFAULT_EMITTER)
        for fn, text, label, before, after in cases:
            with self.subTest(fn=fn), tempfile.TemporaryDirectory() as folder:
                [fixture] = harness.selected_fixtures([f"U64Ops.{fn}"])
                out = Path(folder)
                (out / "U64Ops").mkdir()
                probe = harness.certificate_preflight.Group(harness.BYTE_MUTATIONS)

                def emit(command, *_):
                    if command[0] == "shared":
                        command[2].write_text(text)

                with patch.object(harness, "prepare", return_value=(None, {})), patch.object(harness, "run", emit):
                    harness.certify_fixture(ROOT, out, out, "compact", "shared", {}, out, fixture, probe=probe)
                [model] = probe.models
                self.assertIn((label, text.replace(before, after), {"mismatch"}), model.cases)
                self.assertEqual(len(model.cases), 4)
                with self.assertRaises(AssertionError):
                    harness.default_edits("U64Ops", fn, text.replace(before, after))


class WrappingMulTests(unittest.TestCase):
    text = "const $c = ($a & 65535) * $b + (($a >>> 16) * $b << 16) >>> 0;"

    def edits(self, text):
        return dict(harness.default_edits("DefaultWrapping", "wrapping_mul_u32", text))

    def test_exact_shape_and_independent_controls(self):
        self.assertEqual(self.edits(self.text), {
            "low product mask narrowed": self.text.replace("65535", "65534"),
            "rounded product": "const $c = $a * $b >>> 0;",
            "product changed to square": self.text.replace("$b", "$a"),
        })
        long_name = self.text.replace("$a", "$s65535_left")
        self.assertEqual(self.edits(long_name)["low product mask narrowed"],
                         long_name.replace(" & 65535)", " & 65534)"))
        for text in (self.text + self.text, self.text.replace("$b", "$a"),
                     self.text.replace("* $b <<", "* $c <<"), self.text.replace("16", "17"),
                     self.text.replace("65535", "65534"), "const $c = $a * $b >>> 0;"):
            with self.subTest(text=text), self.assertRaisesRegex(AssertionError, "expected one target"):
                self.edits(text)

    def test_product_square_requires_translation_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "Gmul.lean"

            def check(claim, prop, count=1):
                path.write_text(f"theorem e0_{claim} : {prop}\n  x := by\n  decide_closed_kernel\n")
                error = (f"{path}:3:2: error: (kernel) application type mismatch id (Eq.refl true) "
                         f"argument has type true = true but function has type decide ({prop} x) = true\n")
                with patch.object(harness, "require_rejection", return_value=error * count):
                    harness.require_kernel_refusal(None, path, "square", translation="mul")

            check("mul_checks", "AeneasJsCoreCheck.chkTop")
            for args in (("other_checks", "AeneasJsCoreCheck.chkTop"),
                         ("mul_checks", "AeneasJsCoreCheck.chkTop", 2),
                         ("mul_computes", "Option.map Tree.canon (symExport program)")):
                with self.subTest(args=args), self.assertRaisesRegex(AssertionError, "named correspondence"):
                    check(*args)

    def test_separate_shared_registration_and_preflight(self):
        name, fn = "DefaultWrapping", "wrapping_mul_u32"
        [fixture] = harness.selected_fixtures([f"{name}.{fn}"])
        self.assertIn(name, harness.DEFAULT_EMITTER)
        self.assertIn(name, harness.PER_EXPORT_AENEAS)
        self.assertNotIn(fn, harness.selected_fixtures(["Wrapping"])[0][4])
        with tempfile.TemporaryDirectory() as folder:
            out = Path(folder)
            unit = out / name / fn
            unit.mkdir(parents=True)
            llbc = unit / "DefaultWrapping.llbc"
            probe = harness.certificate_preflight.Group(harness.BYTE_MUTATIONS)

            def emit(command):
                self.assertEqual(command[:2], ["shared", llbc])
                command[2].write_text(self.text)

            with patch.object(harness, "prepare", return_value=(llbc, {})) as prepare, \
                    patch.object(harness, "run", emit):
                harness.certify_fixture(ROOT, out, out, "compact", "shared", {}, out, fixture, probe=probe)
            self.assertEqual(prepare.call_args.kwargs["start_from"], fn)
            [model] = probe.models
            self.assertEqual(model.cases[-1], ("product changed to square", self.text.replace("$b", "$a"),
                                                {"mismatch"}))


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

    def test_target_binding_only_for_usize_comparisons_and_byte_reads(self):
        for selector, bound, changed in [
            ("CompareNot.ge_u32", False, None), ("CompareNotU8.lt_u8", False, None),
            ("CompareNotUsize.ge_usize", True, None), ("CompareNotUsize.gt_usize", True, None),
            ("ByteIndex.read_byte", True, None), ("ByteEmpty.byte_empty", True, None),
            ("CompareNotUsize.ge_usize", True, "llbc_sha256"), ("ByteIndex.read_byte", True, "lean_sha256"),
        ]:
            with self.subTest(selector=selector, changed=changed), tempfile.TemporaryDirectory() as directory:
                fixture, = harness.selected_fixtures([selector])
                name, fn = selector.split(".")
                out = Path(directory)
                module, llbc = out / f"{name}.lean", out / f"{name}.llbc"
                module.write_text("module\n")
                llbc.write_text(json.dumps({"translated": {
                    "target_information": [{"key": "test", "value": {"target_pointer_size": 8}}],
                    "type_decls": [],
                }}))

                def export(root, env, requests):
                    request, = requests
                    header = out / "target.json"
                    flags = ["--source-target64", header, llbc, module] if bound else []
                    self.assertEqual(request[5:], ["--closed-calls", *flags])
                    self.assertEqual(header.exists(), bound)
                    unit = {"functions": [{"parameters": [], "result": "bool"}]}
                    if bound:
                        target = json.loads(header.read_text())
                        self.assertEqual(target["llbc_sha256"], sha256(llbc.read_bytes()).hexdigest())
                        self.assertEqual(target["lean_sha256"], sha256(module.read_bytes()).hexdigest())
                        if changed:
                            # Even a matching replacement on disk cannot change the expected digest.
                            target[changed] = "0" * 64
                            header.write_text(json.dumps(target))
                        unit["source_target"] = target
                    request[2].write_text(json.dumps(unit))
                    request[3].touch()

                with patch.object(harness, "run"), patch.object(harness, "export_trees", export):
                    if changed:
                        with self.assertRaisesRegex(AssertionError, "exported source target"):
                            harness.prepare(ROOT, out, {}, out, out, *fixture, start_from=fn)
                        self.assertFalse((out / f"{fn}.manifest.json").exists())
                        continue
                    harness.prepare(ROOT, out, {}, out, out, *fixture, start_from=fn if bound else None)
                manifest = json.loads((out / f"{fn}.manifest.json").read_text())
                if bound:
                    self.assertEqual(manifest["source_artifacts"], {
                        "module_name": name, "llbc": llbc.read_text(), "lean_module": module.read_text()})
                else:
                    self.assertNotIn("source_artifacts", manifest)

    def test_default_target_requires_agreement_and_rejection_claims(self):
        for selector in ("CompareNotUsize.ge_usize", "ByteIndex.read_byte"):
            fixture, = harness.selected_fixtures([selector])
            name, fn = selector.split(".")
            with tempfile.TemporaryDirectory() as directory:
                out = Path(directory)
                (out / name / fn).mkdir(parents=True)
                for claim in ("agrees", "rejects"):
                    marker = f"'G{fn}.e0_{fn}_{claim}' depends on axioms: [propext]"
                    (out / name / fn / f"{fn}.mjs").write_text("original")
                    checked = subprocess.CompletedProcess([], 0, parsed(f"G{fn}") + marker, "")
                    with self.subTest(selector=selector, claim=claim), patch.object(harness, "run"), \
                            patch.object(harness, "prepare", return_value=(out / "input.llbc", {})), \
                            patch.object(harness, "default_edits", return_value=[("edit", "other")]), \
                            patch.object(harness, "malformed_default", return_value=None), \
                            patch.object(harness, "generate_reflected", fixture_proofs), \
                            patch.object(harness, "kernel", return_value=checked):
                        with self.assertRaisesRegex(AssertionError, "incomplete source-bound"):
                            harness.certify_fixture(ROOT, out, out, "compact", "default", {}, out, fixture)

    def test_byte_index_checks_bounds_on_the_fresh_positive_module(self):
        fixture, = harness.selected_fixtures(["ByteIndex.read_byte"])
        bounds = ("AeneasJsCoreCheck.export_bad_offset", "Gread_byte.index_bounds")
        for fault in (None, "missing", "stale", *bounds, "sorryAx"):
            with self.subTest(fault=fault), tempfile.TemporaryDirectory() as directory:
                base = Path(directory)
                out = base / "ByteIndex/read_byte"
                out.mkdir(parents=True)
                module = out / "Gread_byte.olean"
                if fault == "stale":
                    module.touch()
                certificate = out / "Gread_byte.lean"

                def invoke(cmd, env=None, check=False):
                    if cmd[0] == "emit":
                        cmd[2].write_text("function $guard($a, $i) { if (!($a instanceof Uint8Array)) throw 0; "
                                          "if ($i >= $a.length) throw 0; const $v = $a[$i]; return $v; }")
                        return
                    if cmd[-1] == certificate:
                        self.assertEqual(cmd[-3:], ["-o", module, certificate])
                        if fault != "missing":
                            module.write_bytes(b"fresh")
                        claims = ("Gread_byte.e0_read_byte_agrees", "Gread_byte.e0_read_byte_rejects")
                    else:
                        self.assertEqual(cmd[-1], ROOT / "proof/AeneasDefaultIndex.lean")
                        self.assertNotIn("-o", cmd)
                        self.assertEqual(env["LEAN_PATH"], f"{out}:checker")
                        claims = bounds
                    axiom = "sorryAx" if claims == bounds and fault == "sorryAx" else "propext"
                    text = "".join(f"'{c}' depends on axioms: [{axiom}]\n" for c in claims if c != fault)
                    if cmd[-1] == certificate:
                        text = parsed("Gread_byte") + text
                    return subprocess.CompletedProcess(cmd, 0, text, "")

                reason = "certificate module" if fault in ("missing", "stale") else "bounds proof"
                expected = self.assertRaisesRegex(AssertionError, reason) if fault else contextlib.nullcontext()
                with patch.object(harness, "run", invoke), patch.object(harness, "generate_reflected", fixture_proofs), \
                        patch.object(harness, "prepare", return_value=(out / "input.llbc", {"LEAN_PATH": "checker"})), \
                        patch.object(harness, "reject_malformed"), patch.object(harness, "refuted"), \
                        contextlib.redirect_stdout(io.StringIO()), expected:
                    result = harness.certify_fixture(ROOT, base, base, "compact", "emit", {}, base, fixture)
                    self.assertEqual(result["mutations"], [["read_byte", "byte offset ignored"],
                                                           ["read_byte", "bounds check weakened"]])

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


def mask_module(*, split):
    """Keep the public route, debug arms and block calls of the two shared profiles."""
    code = []

    def function(name, body):
        code.append(f"function ${name}($n) {{\n{indent(body, '  ')}\n}}\n")

    def branch(test, yes, no):
        def emit(side, body):
            if not split:
                return indent(body, "  ")
            helper = f"{test}_{side}_block"
            function(helper, body)
            return f"  return ${helper}($n);"

        return f"if (${test}) {{\n{emit('yes', yes)}\n}} else {{\n{emit('no', no)}\n}}"

    halfway = ("const $zero = 0n;\nconst $is_zero = $n === $zero;\n"
               + branch("is_zero", "const $reply = 0n;\nreturn $reply;",
                        "const $result = $nth_bit_kernel($n - 1n);\nreturn $result;"))
    mask = ("const $max = 64n;\nconst $is_max = $n === $max;\n"
            + branch("is_max", "const $ones = 18446744073709551615n;\nconst $copy = $ones;\nreturn $copy;",
                     "return (1n << $n) - 1n;"))
    bit = "const $one = 1n;\nconst $result = $helper_checkedShlU64($one, $n);\nreturn $result;"
    for name, op, body in (("lower_n_halfway", "<=", halfway), ("lower_n_mask", "<=", mask),
                           ("nth_bit", "<", bit)):
        enabled, guard = f"{name}_enabled", f"{name}_valid"
        checked = (f"const ${name}_limit = 64n;\nconst ${guard} = $n {op} ${name}_limit;\n"
                   f'const $message = "{name}() overflow in shl.";\n'
                   + branch(guard, body, 'throw new Error("Rust panic");'))
        unchecked = ("const $other = 18446744073709551615n;\nconst $first = 1n;\n"
                     "const $last = 64n;\nreturn 0n;")
        function(f"{name}_kernel", f"const $debug = true;\nconst ${enabled} = $debug;\n"
                 + branch(enabled, checked, unchecked))
        function(f"{name}_entry", f"return ${name}_kernel($n);")
        code.append(f"export {{ ${name}_entry as {name} }};\n")
    return "".join(code)


class RegistryFixtureTests(unittest.TestCase):
    ptrhash = ('const $x_result = $a_left * $b_right;\n'
               'const $p = $f_checkedMulU64($left, $right);\n'
               'const $n = 32n;\n'
               'const $v = $a ^ $b;\n'
               'const $c = 5871781006564002453n;\n'
               'const $w = $c * $v % 18446744073709551616n;\n')

    module = mask_module(split=False)

    def setUp(self):
        self.out = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.replay = self.enterContext(patch.object(harness.crate_parity, "verify"))
        self.bounds = self.enterContext(patch.object(harness, "check_bounds"))
        self.prepare = self.enterContext(patch.object(harness, "prepare_llbc", return_value=(None, {})))
        self.enterContext(patch.object(harness, "generate_reflected", fixture_proofs))
        self.certify = self.enterContext(patch.object(harness, "certify"))
        self.refute = self.enterContext(patch.object(harness, "refuted"))

    def exercise(self, selector):
        fixture, = harness.selected_fixtures([selector])
        return harness.certify_fixture(ROOT, "bundle", self.out, "compact", "default",
                                       {}, "driver", fixture)

    def check_replay(self, selector, names):
        out = self.out / "MinimalLexical"
        js = out / "minimal-lexical.mjs"

        def replay(root, bundle, env, folder, *, emitter):
            self.assertEqual((folder, emitter), (out, "default"))
            self.assertFalse((folder / "scalar.mjs").exists())
            (folder / "minimal-lexical.llbc").write_bytes(b"original LLBC\n")
            js.write_text(self.module)

        self.replay.side_effect = replay
        result = self.exercise(selector)
        self.replay.assert_called_once()
        chars = out / "char-predicates"
        self.bounds.assert_called_once_with(ROOT, chars / "unicode_ident.llbc",
                                            chars / "unicode_ident-wasm.llbc", {})
        llbc = out / "MinimalLexical.llbc"
        self.prepare.assert_called_once_with(ROOT, "bundle", {}, "driver", llbc, None, "Masks.mask", names)
        self.assertEqual(llbc.read_bytes(), b"original LLBC\n")
        self.assertEqual(result["exports"], names)
        self.assertEqual([c.args[4] for c in self.certify.call_args_list], names)
        for c in self.certify.call_args_list:
            self.assertEqual(c.args[5], js)
            self.assertTrue(c.kwargs["require_claims"])
        mutations = [c.args for c in self.refute.call_args_list]
        self.assertEqual([[args[4], args[3]] for args in mutations], result["mutations"])
        self.assertEqual([args[4] for args in mutations], [fn for fn in names for _ in range(2)])
        self.assertEqual(len({args[7] for args in mutations}), len(mutations))
        for args in mutations:
            self.assertEqual(args[5:7], (js, self.module))
            self.assertNotEqual(args[7], self.module)

    def test_all_claims_use_replayed_module(self):
        self.check_replay("MinimalLexical", ["lower_n_halfway", "lower_n_mask", "nth_bit"])

    def test_ordinary_claims_use_replayed_module(self):
        self.module = mask_module(split=True)
        self.check_replay("MinimalLexical", ["lower_n_halfway", "lower_n_mask", "nth_bit"])

    def test_both_mask_profiles_edit_the_same_checked_operations(self):
        changes = {
            "lower_n_halfway": [
                ("zero case moved", "$zero = 0n", "$zero = 1n"),
                ("callee rejects bits 62 and 63", "$nth_bit_limit = 64n", "$nth_bit_limit = 62n"),
            ],
            "lower_n_mask": [
                ("mask limit moved", "$max = 64n", "$max = 63n"),
                ("all bits changed", "$ones = 18446744073709551615n", "$ones = 18446744073709551614n"),
            ],
            "nth_bit": [
                ("last bit rejected", "$nth_bit_limit = 64n", "$nth_bit_limit = 63n"),
                ("bit moved", "$one = 1n", "$one = 2n"),
            ],
        }
        for split in (False, True):
            text = mask_module(split=split)
            for name, pairs in changes.items():
                with self.subTest(split=split, name=name):
                    edits = list(harness.registry_edits(name, text))
                    self.assertEqual(edits, [(label, text.replace(old, new)) for label, old, new in pairs])
                    for stale in [text * 2, *(result for _, result in edits)]:
                        with self.assertRaisesRegex(AssertionError, "exactly one"):
                            list(harness.registry_edits(name, stale))

    def test_mask_edits_refuse_ambiguous_or_disconnected_targets(self):
        for split in (False, True):
            text = mask_module(split=split)
            for name, before, after in [
                ("lower_n_halfway", "= $nth_bit_kernel(", "= $other_kernel("),
                ("lower_n_mask", "const $debug = true;", "const $debug = false;"),
                ("lower_n_mask", "return $copy;", "const $more = 18446744073709551615n; return $copy;"),
                ("lower_n_mask", "return $copy;", "return 0n;"),
                ("nth_bit", "if ($nth_bit_valid)", "if ($other)"),
                ("nth_bit", "$helper_checkedShlU64($one,", "$helper_checkedShlU64($other,"),
            ]:
                changed = text.replace(before, after)
                with self.subTest(split=split, before=before), self.assertRaisesRegex(AssertionError, "exactly one"):
                    list(harness.registry_edits(name, changed))

        # A block must have one definition and one incoming edge.
        text = mask_module(split=True)
        for before, after in [
            ("function $is_max_yes_block(", "function $moved("),
            ("return $is_max_no_block(", "return $is_max_yes_block("),
        ]:
            with self.subTest(before=before), self.assertRaisesRegex(AssertionError, "exactly one"):
                list(harness.registry_edits("lower_n_mask", text.replace(before, after)))

    def test_one_selector_preserves_all_exports_in_replayed_module(self):
        self.check_replay("MinimalLexical.nth_bit", ["nth_bit"])

    def test_nom_edits_follow_the_selected_export_in_the_combined_module(self):
        names = list(harness.crate_parity.NOM_PREDICATES)
        starts = ["65", "48", "48", "48", "$s0_kernel($v)", "32", "10"]

        def module(values):
            return "".join(
                f"function $s{i}_kernel($x) {{ const $v = $x; const $test = {value}; return $test; }}\n"
                f"function $e{i}_entry($x) {{ return $s{i}_kernel($x); }}\n"
                f"export {{ $e{i}_entry as {name} }};\n"
                for i, (name, value) in enumerate(zip(names, values, strict=True)))

        original = module(starts)

        def replay(root, bundle, env, folder, *, emitter):
            (folder / "nom.llbc").write_bytes(b"registry")
            (folder / "nom.mjs").write_text(original)

        self.replay.side_effect = replay
        result = self.exercise("NomPredicates")
        self.replay.assert_called_once()
        self.assertEqual(self.prepare.call_args.args[5:], (None, "NomPredicatesModel.character", names))
        self.assertEqual(result["exports"], names)
        self.assertEqual([c.args[4] for c in self.certify.call_args_list], names)
        self.assertTrue(all(c.kwargs["require_claims"] for c in self.certify.call_args_list))
        self.assertEqual([c.args[4] for c in self.refute.call_args_list], names)
        for i, call in enumerate(self.refute.call_args_list):
            changed = starts.copy()
            changed[i] = "$s1_kernel($v)" if i == 4 else str(int(starts[i]) + 1)
            self.assertEqual(call.args[6:8], (original, module(changed)))
            self.assertTrue(call.kwargs["require_translation"])
            for stale in (original * 2, module(changed), ""):
                with self.subTest(fn=names[i]), self.assertRaisesRegex(AssertionError, "one nom target"):
                    list(harness.registry_edits(names[i], stale))

    def test_ptrhash_active_edits_are_exact_and_unique(self):
        for fn, changes in {
            "fast_reduct32": [("32n;", "31n;"), ("$a_left * $b_right", "$a_left + $b_right"),
                              ("$left, $right", "$left, $left")],
            "hash_pilot": [("5871781006564002453n", "5871781006564002454n"),
                           ("$a ^ $b", "$a | $b"), ("$a ^ $b", "$a ^ $a"),
                           ("$c * $v", "$c * $c")],
        }.items():
            edits = dict(harness.registry_edits(fn, self.ptrhash))
            self.assertEqual(list(edits.values()), [self.ptrhash.replace(a, b) for a, b in changes])
            for stale in [self.ptrhash * 2, *edits.values()]:
                with self.subTest(fn=fn, stale=stale), self.assertRaisesRegex(AssertionError, "exactly one target"):
                    list(harness.registry_edits(fn, stale))

    def test_ptrhash_preflight_requires_correspondence_for_supported_edits(self):
        fixture, = harness.selected_fixtures(["PhfPtrhash"])
        group = harness.certificate_preflight.Group(harness.BYTE_MUTATIONS)

        def replay(root, bundle, env, folder, *, emitter):
            (folder / "ptrhash.llbc").write_bytes(b"pair")
            (folder / "ptrhash.mjs").write_text(self.ptrhash)

        self.replay.side_effect = replay
        harness.certify_fixture(ROOT, "bundle", self.out, "compact", "default", {}, "driver", fixture,
                                probe=group)
        self.assertTrue(self.prepare.call_args.kwargs["preflight"])
        self.bounds.assert_not_called()
        self.assertEqual([m.export for m in group.models], ["fast_reduct32", "hash_pilot"])
        self.assertEqual([len(m.cases) for m in group.models], [4, 5])
        for model in group.models:
            for label, _, expected in model.cases[1:]:
                self.assertEqual(expected, {"symbolic", "mismatch"} if label == "pilot xor changed to or"
                                 else {"mismatch"})

    def test_two_registry_groups_share_one_isolated_native_run(self):
        def replay(root, bundle, env, folder, *, emitter):
            self.assertEqual(emitter, Path("default"))
            for stem, body in [("minimal-lexical", self.module), ("ptrhash", self.ptrhash)]:
                (folder / f"{stem}.llbc").write_bytes(stem.encode())
                (folder / f"{stem}.mjs").write_text(body)
                (folder / f"{stem}.d.mts").write_text("declarations")

        self.replay.side_effect = replay
        for workers in (1, 2):
            out = self.out / str(workers)
            manifest = out / "manifest.json"
            args = ["scheduler", str(ROOT), "bundle", str(out), "compact", "default", "--only",
                    "PhfPtrhash.hash_pilot,MinimalLexical.nth_bit"]
            with patch.object(harness, "stage_driver"), patch.object(sys, "argv", args), \
                    patch.dict(os.environ, {"VETCH_AENEAS_FIXTURE_WORKERS": str(workers),
                                            "VETCH_AENEAS_FIXTURE_MANIFEST": str(manifest)}):
                harness.main()
            self.replay.assert_called_once()
            chars = self.replay.call_args.args[3] / "char-predicates"
            self.bounds.assert_called_once_with(ROOT, chars / "unicode_ident.llbc",
                                                chars / "unicode_ident-wasm.llbc", self.replay.call_args.args[2])
            self.assertFalse(self.replay.call_args.args[3].exists())
            results = json.loads(manifest.read_text())
            self.assertEqual([(r["fixture"], r["exports"]) for r in results],
                             [("MinimalLexical", ["nth_bit"]), ("PhfPtrhash", ["hash_pilot"])])
            self.assertEqual(len(results[1]["mutations"]), 4)
            llbc = out / "PhfPtrhash/PhfPtrhash.llbc"
            self.assertEqual(llbc.read_bytes(), b"ptrhash")
            self.assertEqual((llbc.parent / "ptrhash.mjs").read_text(), self.ptrhash)
            self.assertEqual((llbc.parent / "ptrhash.d.mts").read_text(), "declarations")
            pair, = [c for c in self.prepare.call_args_list if c.args[4] == llbc]
            self.assertEqual(pair.args[5:], (None, "PhfModel.ptrhash", ["hash_pilot"]))
            self.assertEqual(self.certify.call_count, 2)
            for call in self.certify.call_args_list:
                self.assertTrue(call.kwargs["require_claims"])
            for call in self.refute.call_args_list:
                if call.args[4] == "hash_pilot":
                    self.assertEqual(call.args[6], self.ptrhash)
                    self.assertEqual(call.kwargs["require_translation"], call.args[3] != "pilot xor changed to or")
            for mock in (self.replay, self.bounds, self.prepare, self.certify, self.refute):
                mock.reset_mock()

    def check_shared_failure(self, message):
        replay = harness.registry_batch(ROOT, "bundle", {}, "default", self.out)
        for fixture in harness.REGISTRY_FIXTURES:
            with self.assertRaisesRegex(RuntimeError, message):
                harness.certify_fixture(ROOT, "bundle", self.out, "compact", "default", {},
                                        "driver", fixture, registry=replay)
        self.replay.assert_called_once()
        for step in (self.prepare, self.certify, self.refute):
            step.assert_not_called()

    def test_shared_parity_failure_cannot_publish_or_retry_partial_inputs(self):
        self.replay.side_effect = ValueError("native mismatch")
        self.check_shared_failure("native mismatch")
        self.bounds.assert_not_called()

    def test_registry_preflight_runs_parity_once_without_kernel_replay(self):
        self.replay.side_effect = None
        replay = harness.registry_batch(ROOT, "bundle", {}, "default", self.out, preflight=True)
        self.assertEqual(replay(), replay())
        self.replay.assert_called_once()
        self.bounds.assert_not_called()

    def test_shared_trie_failure_stops_all_registry_certificates(self):
        self.bounds.side_effect = ValueError("unsafe lookup")
        self.check_shared_failure("unsafe lookup")
        self.bounds.assert_called_once()

    def test_parity_failure_stops_certification(self):
        self.replay.side_effect = RuntimeError("native mismatch")
        with self.assertRaisesRegex(RuntimeError, "native mismatch"):
            self.exercise("MinimalLexical")
        for step in (self.bounds, self.prepare, self.certify, self.refute):
            step.assert_not_called()

    def test_mutation_targets_must_be_unique(self):
        for fn in harness.crate_parity.MASKS:
            for text in ("", self.module * 2):
                with self.subTest(fn=fn, text=text), self.assertRaisesRegex(AssertionError, "exactly one"):
                    list(harness.registry_edits(fn, text))


class CollectionTextTests(unittest.TestCase):
    def test_each_export_uses_the_selected_shared_module(self):
        direct = harness.certify_collection_text
        group, = harness.selected_fixtures(["CollectionText"])
        self.assertIn(group[0], harness.DEFAULT_EMITTER)
        self.assertEqual(group[4], ["copies", "different", "same", "shout"])
        self.assertEqual(set(group[4]), direct.USES.keys())
        self.assertEqual(set(group[4]), direct.CONTROLS.keys())
        for fn in group[4]:
            fixture, = harness.selected_fixtures([f"CollectionText.{fn}"])
            self.assertEqual(fixture[4], [fn])
            for probe in (None, object()):
                with patch.object(direct, "check") as check:
                    harness.certify_fixture(ROOT, ROOT, ROOT, "unused", "shared", {}, ROOT,
                                            fixture, probe=probe)
                    check.assert_called_once_with(ROOT, ROOT, ROOT / "CollectionText", "shared", {}, fixture,
                                                  harness.run, harness.kernel, preflight=probe is not None)

    def test_standard_library_links_are_exact_and_leave_bodies_unchanged(self):
        direct = harness.certify_collection_text
        for fn, required in direct.USES.items():
            declarations = [f"axiom {name}{direct.EXTERNALS[name][0]}\n" for name in sorted(required)]
            body = f"def {fn} := something\n"
            if direct.RENDER in required:
                body += f"  {direct.RENDER} Str.Insts.CoreFmtDisplay arg\n"
            text = "module\npublic import Aeneas\n" + "".join(declarations) + body
            linked = direct.link_model(text, [fn])
            self.assertNotIn("axiom ", linked)
            self.assertTrue(linked.endswith(body))
            for bad in [text + "axiom extra : Str\n", text + "opaque extra : Str\n",
                        text.replace(declarations[0], ""), text + declarations[0],
                        text.replace(declarations[0], declarations[0].replace(":", " :"))]:
                with self.assertRaises(AssertionError):
                    direct.link_model(bad, [fn])
            if direct.RENDER in required:
                for edited in [" Other.Display", "\n    Other.Display"]:
                    with self.assertRaisesRegex(AssertionError, "Display"):
                        direct.link_model(text.replace(" Str.Insts.CoreFmtDisplay arg", edited + " arg"), [fn])

    def test_result_controls_are_scoped_to_the_exported_callee(self):
        direct = harness.certify_collection_text
        text = ('function $echo($a) {\n\tconst $b = $a + $a;\n\treturn $b;\n}\n'
                'function $noise($a, $b) {\n\treturn $a + $b;\n}\n'
                'function $entry($a) {\n\treturn $echo($a);\n}\n'
                'export { $entry as copies };\n')
        (_, _, changed), = direct.edits("copies", text)
        self.assertEqual(changed, text.replace('$a + $a', '$a + ""'))
        for bad in [text * 2, text.replace("$a + $a", "$a"), text.replace("return $echo", "return $gone")]:
            with self.assertRaises(AssertionError):
                list(direct.edits("copies", bad))

    def test_edited_modules_and_both_option_arms_reach_the_kernel(self):
        direct = harness.certify_collection_text
        folder = ROOT / "tools/collection_text"
        group, = harness.selected_fixtures(["CollectionText"])
        proof, reports = direct.certificate(folder, group[4], False)
        self.assertEqual(len(reports), 19)
        for fn in group[4]:
            self.assertIn(f"theorem checked_{fn} ", proof)
            self.assertIn(f"theorem guards_{fn} ", proof)
            for name in [f"checked_{fn}", f"guards_{fn}"]:
                self.assertIn(f"'CollectionCheck.{name}' {direct.certify_direct.AXIOMS}", reports)
        for case in ["once", "equal", "unequal", "fallback", "suffix"]:
            self.assertIn(f'include_str "{case}.mjs"', proof)
            self.assertIn(f"sample_{case}.refutes Actual.program Wrong_{case}.program", proof)
            self.assertIn(f"theorem refused_{case} ", proof)
        diagnostic, names = direct.certificate(folder, ["shout"], True)
        self.assertEqual(names, ["shout", "shout"])
        self.assertIn("[sample_fallback, sample_suffix]", diagnostic)
        self.assertNotIn("AeneasJsCoreMaps", diagnostic)
        self.assertIn("import AeneasJsCoreMaps", proof)
        self.assertIn("AeneasJsCoreMaps.list_bytes", proof)
        self.assertNotIn("model_copies", diagnostic)


class CollectionPopTests(unittest.TestCase):
    def test_direct_driver_is_selected_for_group_and_export(self):
        direct = harness.certify_collection_pop
        group, = harness.selected_fixtures(["CollectionPop"])
        self.assertIn(group[0], harness.DEFAULT_EMITTER)
        fixture, = harness.selected_fixtures(["CollectionPop.pop_twice"])
        self.assertEqual(group, fixture)
        self.assertEqual(fixture[4], ["pop_twice"])
        for probe in (None, object()):
            with patch.object(direct, "check") as check:
                harness.certify_fixture(ROOT, ROOT, ROOT, "unused", "shared", {}, ROOT,
                                        fixture, probe=probe)
                check.assert_called_once_with(ROOT, ROOT, ROOT / "CollectionPop", "shared", {}, fixture,
                                              harness.run, harness.kernel, preflight=probe is not None)

    def test_models_only_the_pinned_vec_pop_declaration(self):
        direct = harness.certify_collection_pop
        head = "module\npublic import Aeneas\n"
        body = "def pop_twice_loop.body := original\n"
        text = head + direct.POP + body
        linked = direct.link_model(text, ["pop_twice"])
        self.assertEqual(linked, head + direct.LINKED + body)
        self.assertNotIn("axiom ", linked)
        for bad in [text + "axiom extra : Nat\n", text + "opaque extra : Nat\n",
                    text.replace("Option T", "List T"), text + direct.POP,
                    text.replace(head, ""), head + body]:
            with self.assertRaises(AssertionError):
                direct.link_model(bad, ["pop_twice"])

    def test_edits_are_independent_and_refuse_missed_or_duplicate_targets(self):
        direct = harness.certify_collection_pop
        order = "return $s1_block($a, $b);"
        radix = "const n = 10;"
        panic = 'throw new Error("Rust panic");'
        product = f"if ($s2_product > 0xffffffff) {{ {panic} }}"
        total = f"if ($s3_sum > 0xffffffff) {{ {panic} }}"
        text = "\n".join([order, radix, product, total])
        changed = {case: result for case, _, result in direct.edits("pop_twice", text)}
        self.assertEqual(changed, {
            "order": text.replace(order, "return $s1_block($b, $a);"),
            "radix": text.replace(radix, "const n = 11;"),
            "product": text.replace(product, product.replace(panic, "return 0;")),
            "sum": text.replace(total, total.replace(panic, "return 0;")),
        })
        for line in text.splitlines():
            for bad in (text + line, text.replace(line, "")):
                with self.assertRaisesRegex(AssertionError, "expected one edit"):
                    list(direct.edits("pop_twice", bad))

    def test_preflight_and_kernel_use_the_same_four_controls(self):
        direct = harness.certify_collection_pop
        folder = ROOT / "tools/collection_pop"
        diagnostic, names = direct.certificate(folder, ["pop_twice"], True)
        self.assertEqual(names, ["pop_twice"] * 4)
        self.assertNotIn("JsCoreSymSound", diagnostic)
        self.assertNotIn("theorem checked_pop_twice", diagnostic)
        proof, reports = direct.certificate(folder, ["pop_twice"], False)
        self.assertEqual(len(reports), 11)
        for name in ["checked_pop_twice", "guards_pop_twice"]:
            self.assertIn(f"'PopCheck.{name}' {direct.certify_direct.AXIOMS}", reports)
        for case in ["order", "radix", "product", "sum"]:
            self.assertIn(f"def sample_{case} ", diagnostic)
            self.assertIn(f'include_str "{case}.mjs"', proof)
            self.assertIn(f"theorem refused_{case} ", proof)
            self.assertIn(f"'PopCheck.refused_{case}' {direct.certify_direct.AXIOMS}", reports)


class SignedRemainderGapTests(unittest.TestCase):
    def test_separate_witnesses_for_panic_and_option_fallback(self):
        folder = ROOT / "tools/signed_words"
        for fn, name, outcome in (
            ("rem_i32", "remainder_disagrees", ".error .thrown"),
            ("checked_rem_i32", "checked_remainder_disagrees", ".ok (.num 7, [])"),
        ):
            with self.subTest(fn=fn):
                script, expected = check_signed_remainder.disagreement(folder, [fn], False)
                self.assertIn('include_str "actual.mjs"', script)
                self.assertIn(f'SignedModel.{fn} (I32.ofIntCore (-2147483648)', script)
                self.assertIn(f'"{fn}" [.num (-2147483648), .num (-1)] =\n      {outcome}', script)
                self.assertEqual([r.split("'")[1] for r in expected], ["Emitted.parsed", name])
                with self.assertRaises(ValueError):
                    check_signed_remainder.disagreement(folder, [fn], True)

    def test_ambiguous_or_unrelated_counterexample_is_rejected(self):
        for exports in ([], ["div_i32"], ["rem_i32", "checked_rem_i32"]):
            with self.subTest(exports=exports), self.assertRaises(ValueError):
                check_signed_remainder.disagreement(ROOT / "tools/signed_words", exports, False)


class SignedArithmeticTests(unittest.TestCase):
    def test_dispatch_uses_shared_module_for_groups_and_exports(self):
        direct = harness.certify_signed_arithmetic
        fixtures = harness.selected_fixtures(direct.GROUPS)
        self.assertEqual({f[0] for f in fixtures}, direct.GROUPS)
        self.assertLessEqual(direct.GROUPS, harness.DEFAULT_EMITTER)
        self.assertEqual({fn for f in fixtures for fn in f[4]}, direct.CONTROLS.keys())
        for name, _, _, _, exports in fixtures:
            for fn in exports:
                selected, = harness.selected_fixtures([f"{name}.{fn}"])
                self.assertEqual(selected[4], [fn])
                for probe in (None, object()):
                    with patch.object(direct, "check") as check:
                        harness.certify_fixture(ROOT, ROOT, ROOT, "unused", "shared", {}, ROOT,
                                                selected, probe=probe)
                        check.assert_called_once_with(ROOT, ROOT, ROOT / name, "shared", {}, selected,
                                                      harness.run, harness.kernel, preflight=probe is not None)

    def test_negation_models_are_selected_for_both_checker_modes(self):
        from verify_certificates import checker_roots
        checked, wrapped = "AeneasCheckedNeg", "AeneasWrappingNeg"
        for preflight in (True, False):
            for selector, expected in [
                ("WordNegation", {checked, wrapped}),
                ("WordNegation.checked_neg_i32", {checked}),
                ("WordNegation.wrapping_neg_i32", {wrapped}),
                ("WordNegation.wrapping_neg_u32", {wrapped}),
                ("SignedArithmetic.neg_i32", set()),
            ]:
                self.assertEqual(set(checker_roots([selector], preflight)) & {checked, wrapped}, expected)

    def test_only_the_pinned_sign_pattern_is_normalized(self):
        direct = harness.certify_signed_arithmetic
        body = direct.SIGN_MATCH
        other = "def other : Std.I32 := (-1)#iscalar\n"
        expected = body.replace("(-1)#iscalar", "4294967295#iscalar") + other
        self.assertEqual(direct.link_model(body + other, ["sign"]), expected)
        self.assertEqual(direct.link_model(other, ["less_i32"]), other)
        for bad in [body + body, other, body.replace("Std.I32", "Std.I64"), body.replace("3#u32", "4#u32"),
                    body + "axiom extra : Nat\n", body + "opaque extra : Nat\n"]:
            with self.assertRaises(AssertionError):
                direct.link_model(bad, ["sign"])

    def test_scoped_edits_preserve_other_blocks_and_reject_ambiguity(self):
        direct = harness.certify_signed_arithmetic

        def edits(fn, body):
            # A second block contains the same targets but is unreachable from this export.
            code = ("function $entry($x, $y) {\n\treturn $block($x, $y);\n}\n"
                    "function $block($x, $y) {\n" + body + "}\n")
            other = "function $other($x, $y) {\n" + body + "}\n"
            text = code + other + "export { $entry as " + fn + " };\n"
            changed = {case: mutated for case, _, mutated in direct.edits(fn, text)}
            for mutated in changed.values():
                self.assertIn(other, mutated)
            for bad in [text + text, text.replace(body, ""), text.replace(body, body * 2)]:
                with self.assertRaisesRegex(AssertionError, "expected one"):
                    list(direct.edits(fn, bad))
            return changed

        sub = "\tconst $a = $x - $y;\n\tif ($a < -0x80000000) {}\n"
        add = "\tconst $b = $a + $n;\n\tif ($b < -0x80000000) {}\n"
        changed = edits("shifted", "\tconst $n = -7;\n" + add)
        self.assertIn("$n = -6;", changed["wrong_shifted"])
        self.assertIn("$b < -2147483649", changed["lower_shifted"])
        changed = edits("masked", "\tconst $width = 4;\n\tconst $v = ($x & $mask) >>> 0;\n")
        self.assertIn("$width = 5;", changed["width_masked"])
        self.assertIn("$x | $mask", changed["wrong_masked"])
        changed = edits("offset", sub + "\tconst $n = -7;\n" + add)
        self.assertIn("$a < -2147483649", changed["first_offset"])
        self.assertIn("$b < -2147483656", changed["second_offset"])
        self.assertIn("$n = -6;", changed["wrong_offset"])
        changed = edits("once", "\tconst $v = $consume_kernel($x, $y);\n")
        self.assertIn("$consume_kernel($y, $x)", changed["swapped_once"])
        self.assertIn("$consume_kernel($x, $x)", changed["repeated_once"])
        changed = edits("generic", "\tconst $a = $apply_kernel($y, $x);\n"
                                   "\tconst $b = $twice_kernel($x);\n"
                                   "\tconst $c = $sum_checkedAddU32($a, $b);\n")
        self.assertIn("$apply_kernel($x, $x)", changed["capture_generic"])
        self.assertIn("$b = 0;", changed["double_generic"])
        self.assertIn("$b = $x * 2;", changed["once_generic"])
        self.assertIn("$c = $a;", changed["sum_generic"])
        self.assertIn("$apply_kernel($y, $y)", changed["maximum_generic"])
        body = ('\tconst $a = $x + $y;\n'
                '\tconst $o = $a > 0xffffffff ? null : { ["value"]: $a + 0 };\n')
        changed = edits("checked_add_u32", body)
        self.assertIn("$a = $x - $y;", changed["wrong_checked_add_u32"])
        self.assertIn('$a + 0', changed["wrong_checked_add_u32"])
        self.assertIn("$a > 0xfffffffe", changed["upper_checked_add_u32"])
        changed = edits("checked_mul_u32", body.replace("$x + $y", "$x * $y"))
        self.assertIn("$a = $x + $y;", changed["wrong_checked_mul_u32"])
        self.assertIn("$a > 0xfffffffe", changed["upper_checked_mul_u32"])
        self.assertIn('$a > 0xffffffff ? { ["value"]: 1 }', changed["large_checked_mul_u32"])
        rem = '\tconst $o = $y === 0 ? null : { ["value"]: $x % $y };\n'
        changed = edits("checked_rem_u32", rem)
        self.assertIn("$y % $x", changed["swap_checked_rem_u32"])
        self.assertIn('$y === 0 ? { ["value"]: 1 }', changed["zero_checked_rem_u32"])
        product = ("\tconst $v = $x * $y + 0;\n"
                   "\tif ($v < -0x80000000 || $v > 0x7fffffff) {}\n")
        for fn in ("mul_i32", "checked_mul_i32", "checked"):
            changed = edits(fn, product + "\tconst $default = -1;\n")
            self.assertIn("$v = $x * $y | 0;", changed[f"rounded_{fn}"])
            self.assertIn("$v = $x + $y + 0;", changed[f"wrong_{fn}"])
        self.assertIn("$default = 0;", changed["fallback_checked"])
        call = ("\tconst $o = $check($x);\n\tconst $r = $unwrap($o);\n"
                "\tconst $v = $x;\n\treturn $v;\n")
        changed = edits("check_unwrap", call)
        self.assertIn("$r = void 0;", changed["ignored_check_unwrap"])
        self.assertIn("return 0;", changed["lost_check_unwrap"])
        shift = "\tconst $n = 31;\n\tconst $s = ($y & $n) >>> 0;\n\tconst $v = $x << $s;\n"
        for fn, body in [("wrapping_shl_i32", shift), ("wrapping_shr_i32", shift.replace(" << ", " >> "))]:
            changed = edits(fn, body)
            self.assertIn("$v = $x >>> $s;", changed[f"wrong_{fn}"])
            self.assertIn("$n = 15;", changed[f"mask_{fn}"])
        checked = edits("checked_neg_i32", "\tconst $x = $v > 0x7fffffff ? null : $v;\n")
        self.assertIn("$v > 0x80000000", checked["upper_checked_neg_i32"])
        self.assertIn("$v > 0x7ffffffe", checked["reject_checked_neg_i32"])
        neg = "\tconst $z = 0;\n\tconst $v = $z - $x >>> 0;\n"
        changed = edits("wrapping_neg_u32", neg)
        self.assertIn("$z = 1;", changed["start_wrapping_neg_u32"])
        changed = edits("wrapping_neg_i32", neg + "\tconst $r = $v | 0;\n")
        self.assertIn("$r = $v | 1;", changed["bit_wrapping_neg_i32"])

    def test_unsigned_product_controls_cover_maximum_and_rounded_overflow(self):
        controls = harness.certify_signed_arithmetic.CONTROLS["checked_mul_u32"]
        products = {c.name: c.args[0] * c.args[1] for c in controls}
        self.assertEqual(products["upper"], 2**32 - 1)
        self.assertGreater(products["large"], 2**53)
        self.assertNotEqual(int(float(products["large"])), products["large"])

    def test_signed_product_overflows_and_unwrap_selections(self):
        direct = harness.certify_signed_arithmetic
        folder = ROOT / "tools/signed_words"
        for fn in ("mul_i32", "checked_mul_i32", "checked"):
            products = {c.name: c.args[0] * c.args[1] for c in direct.CONTROLS[fn]}
            self.assertEqual(products["upper"], 2**31)
            self.assertEqual(products["lower"], -(2**31) - 1)
            self.assertNotEqual(int(float(products["rounded"])), products["rounded"])
            proof, _ = direct.certificate(folder, [fn], False)
            self.assertIn("theorem rounded_signed_word", proof)
            self.assertIn(f"SignedModel.{fn} x y", proof)
            self.assertNotIn("@fallback@", proof)
            if fn != "mul_i32":
                self.assertIn(f"OptionAgreement (SignedModel.{fn} x y)", proof)
                self.assertIn("⟨7#i32," if fn == "checked_mul_i32" else "⟨(-1)#i32,", proof)
        proof, _ = direct.certificate(folder, ["check_unwrap"], False)
        self.assertIn('macro "reduce_option"', proof)
        self.assertIn("rust = .fail .panic", proof)
        self.assertIn('RejectsInvalid Actual.program "check_unwrap" [.i32]', proof)

    def test_signed_division_controls_distinguish_truncation_and_both_panics(self):
        direct = harness.certify_signed_arithmetic
        body = ("function $divide($x, $y) {\n"
                "\tif ($y === 0 || $x === -0x80000000 && $y === -1) {\n"
                '\t\tthrow new Error("Rust panic");\n\t} else {}\n'
                "\tconst $q = ($x - $x % $y) / $y | 0;\n\treturn $q;\n}\n"
                "function $entry($x, $y) {\n\treturn $divide($x, $y);\n}\n"
                "export { $entry as div_i32 };\n")
        changed = {case: text for case, _, text in direct.edits("div_i32", body)}
        self.assertIn("$x >> 1;", changed["floor_div_i32"])
        self.assertIn("$x % $y | 0;", changed["sign_div_i32"])
        self.assertIn("if ($y === 0) { return 0; }", changed["zero_div_i32"])
        self.assertIn("if ($y === 0) {", changed["minimum_div_i32"])
        self.assertNotIn("-0x80000000", changed["minimum_div_i32"])
        for bad in [body.replace("$x %", "$y %"), body.replace("/ $y", "/ $x"),
                    body.replace("=== 0", "=== 1"), body.replace("=== -1", "=== -3")]:
            with self.assertRaisesRegex(AssertionError, "expected one edit"):
                list(direct.edits("div_i32", bad))
        proof, _ = direct.certificate(ROOT / "tools/signed_words", ["div_i32"], False)
        self.assertIn("zeroDivisor (SignedModel.div_i32", proof)
        self.assertIn("overflow (SignedModel.div_i32", proof)
        self.assertIn("rust = .fail .divisionByZero", proof)
        self.assertIn("rust = .fail .integerOverflow", proof)

    def test_preflight_and_strict_proof_cover_the_same_witnesses(self):
        direct = harness.certify_signed_arithmetic
        folder = ROOT / "tools/signed_words"
        for name, count in [("ConstArithmetic", 4), ("SignedArithmetic", 9), ("SignedOrder", 4), ("ClosureOnce", 2),
                            ("SignedDivision", 4), ("CheckedOptions", 8), ("CheckedUnsigned", 7),
                            ("CheckedDivision", 3), ("SignedProduct", 4), ("CheckedProduct", 4),
                            ("SignedUnwrap", 7),
                            ("WrappingShifts", 4), ("WordNegation", 6), ("SignedPick", 2), ("GenericClosure", 5)]:
            fixture, = harness.selected_fixtures([name])
            exports = fixture[4]
            diagnostic, selected = direct.certificate(folder, exports, True)
            proof, reports = direct.certificate(folder, exports, False)
            self.assertEqual(len(reports), 1 + 2 * len(exports) + 2 * count)
            self.assertEqual(selected, [fn for fn in exports for _ in direct.CONTROLS[fn]])
            self.assertNotIn("Actual.program", diagnostic)
            for fn in exports:
                if name == "GenericClosure":
                    self.assertIn('RejectsInvalid Actual.program "generic" [.u32, .u32]', proof)
                    self.assertIn('symExport 100 Actual.program "fixture" "generic"', proof)
                    self.assertIn('SignedModel.generic x k = .fail .integerOverflow', proof)
                    self.assertEqual(diagnostic.count("overflow (SignedModel.generic "), 4)
                    self.assertIn(".num (858993459), .num (0)", diagnostic)
                if name == "SignedPick":
                    self.assertIn('RejectsInvalid Actual.program "pick_i32" [.bool, .i32, .i32]', proof)
                    self.assertIn("SignedModel.pick_i32 first x y = .ok", proof)
                    self.assertIn(".bool true, .num (-2147483648), .num (2147483647)", diagnostic)
                    self.assertIn(".bool false, .num (-2147483648), .num (2147483647)", diagnostic)
                if name == "ConstArithmetic":
                    ty = "i32" if fn == "shifted" else "u32"
                    self.assertIn(f'RejectsInvalid Actual.program "{fn}" [.{ty}]', proof)
                    self.assertIn(f"WordAgreement (SignedModel.{fn} x)", proof)
                    self.assertNotIn("OptionAgreement", proof)
                if name == "WordNegation":
                    ty = "u32" if fn.endswith("_u32") else "i32"
                    self.assertIn(f'RejectsInvalid Actual.program "{fn}" [.{ty}]', proof)
                    if fn == "checked_neg_i32":
                        self.assertIn("AeneasCheckedNeg.checked_value x", proof)
                        self.assertIn("OptionAgreement (SignedModel.checked_neg_i32 x)", proof)
                    else:
                        self.assertIn(f"WordAgreement (SignedModel.{fn} x)", proof)
                if name == "WrappingShifts":
                    self.assertIn(f'RejectsInvalid Actual.program "{fn}" [.i32, .u32]', proof)
                    self.assertIn(f"WordAgreement (SignedModel.{fn} x y)", proof)
                    self.assertIn("U32.ofNatCore (4294967295)", diagnostic)
                if name in {"CheckedOptions", "CheckedUnsigned", "CheckedDivision"}:
                    ty = "u32" if fn.endswith("_u32") else "i32"
                    self.assertIn(f'RejectsInvalid Actual.program "{fn}" [.{ty}, .{ty}]', proof)
                    self.assertIn(f"OptionAgreement (SignedModel.{fn} x y)", proof)
                    if fn == "checked_div_i32":
                        self.assertIn("simp only [SignedModel.checked_div_i32, Aeneas.Std.lift, bind_ok, "
                                      "I32.checked_div, core.num.checked_div_IScalar, IScalar.div", proof)
                    else:
                        self.assertIn(f"simp only [SignedModel.{fn}, Aeneas.Std.lift, bind_ok]", proof)
                    self.assertTrue(all(not case.overflow for case in direct.CONTROLS[fn]))
                for theorem in [f"checked_{fn}", f"guards_{fn}"]:
                    self.assertIn(f"'SignedCheck.{theorem}' {direct.certify_direct.AXIOMS}", reports)
                for control in direct.CONTROLS[fn]:
                    case = f"{control.name}_{fn}"
                    self.assertIn(f"def {case} : Sample", diagnostic)
                    self.assertIn(f'include_str "{case}.mjs"', proof)
                    self.assertIn(f"{case}.refutes Actual.program Wrong_{case}.program", proof)
                    self.assertIn(f"'SignedCheck.refused_{case}' {direct.certify_direct.AXIOMS}", reports)


class SignedWordTests(unittest.TestCase):
    def test_dispatch_uses_shared_selected_roots(self):
        direct = harness.certify_signed
        fixtures = harness.selected_fixtures(direct.GROUPS)
        self.assertEqual({f[0] for f in fixtures}, direct.GROUPS)
        self.assertLessEqual(direct.GROUPS, harness.DEFAULT_EMITTER)
        self.assertEqual({fn for f in fixtures for fn in f[4]}, direct.EDITS.keys() | direct.DIRECT.keys())
        for f in fixtures:
            for fn in f[4]:
                selected, = harness.selected_fixtures([f"{f[0]}.{fn}"])
                self.assertEqual(selected[4], [fn])
                for probe in (None, object()):
                    with patch.object(direct, "check") as check:
                        harness.certify_fixture(ROOT, ROOT, ROOT, "unused", "shared", {}, ROOT,
                                                selected, probe=probe)
                        check.assert_called_once_with(ROOT, ROOT, ROOT / f[0], "shared", {}, selected,
                                                      harness.run, harness.kernel, preflight=probe is not None)

    def test_each_signed_shift_guard_has_its_own_control(self):
        direct = harness.certify_signed
        text = ("if ($s1 < 0 || $s1 >= 32) { throw 0; }\nconst $s2 = $s3 << $s1;\n"
                "if ($s7 < 0 || $s7 >= 32) { throw 0; }\nconst $s8 = $s9 >> $s7;\n"
                "if ($s4 < 0 || $s4 >= 32) { throw 0; }\nconst $s5 = $s6 >>> $s4;\n")
        for fn, rhs in (("shl_i32", "$s1"), ("shr_i32", "$s7"), ("shr_by_i32", "$s4")):
            edits = {case: mutated for case, _, mutated in direct.edits(fn, text)}
            self.assertEqual(edits[f"upper_{fn}"], text.replace(rhs + " >= 32", rhs + " >= 33"))
            if fn == "shr_by_i32":
                self.assertEqual(edits[f"negative_{fn}"], text.replace("$s4 < 0", "$s4 < -1"))
            else:
                self.assertNotIn(f"negative_{fn}", edits)
            for broken in (text * 2, text.replace(rhs + " >= 32", rhs + " >= 30")):
                with self.assertRaisesRegex(AssertionError, "expected one"):
                    list(direct.edits(fn, broken))

    def test_signed_word_panics_and_positive_proof_inventory(self):
        direct = harness.certify_signed
        fixture, = harness.selected_fixtures(["CheckedBits"])
        exports = fixture[4]
        self.assertEqual(exports, ["not_i32", "shl_i32", "shr_i32", "shr_by_i32"])
        proof, reports = direct.certificate(ROOT / "tools/signed_words", exports, False)
        cases = ["wrong_not_i32", "wrong_shl_i32", "upper_shl_i32", "wrong_shr_i32", "upper_shr_i32",
                 "wrong_shr_by_i32", "upper_shr_by_i32", "negative_shr_by_i32"]
        self.assertEqual(len(reports), 1 + 2 * len(exports) + 2 * len(cases))
        for fn in exports:
            self.assertIn(f"theorem checked_{fn} : {fn}_agreement Actual.program", proof)
            self.assertIn(f"theorem guards_{fn} : RejectsInvalid Actual.program", proof)
        for case in cases:
            self.assertIn(f'include_str "{case}.mjs"', proof)
            self.assertIn(f"{case}.refutes Actual.program Wrong_{case}.program", proof)
            self.assertIn(f"'SignedCheck.refused_{case}' {direct.AXIOMS}", reports)
        diag, selected = direct.certificate(ROOT / "tools/signed_words", exports, True)
        self.assertIn("def selected : List Sample := [" + ", ".join(cases) + "]", diag)
        self.assertEqual(selected, [case.split("_", 1)[1] for case in cases])

    def test_partial_extraction_cannot_certify(self):
        out = Path(self.enterContext(tempfile.TemporaryDirectory())) / "out"

        def partial(cmd, env):
            roots = [x for x in cmd if str(x).startswith("--start-from")]
            self.assertEqual(roots, ["--start-from=crate::or_i32"])
            (out / "SignedSource.llbc").write_text('{"has_errors": true}')

        fixture, = harness.selected_fixtures(["SignedBitwise.or_i32"])
        with self.assertRaisesRegex(AssertionError, "incomplete signed LLBC"):
            harness.certify_signed.check(ROOT, ROOT, out, "shared", {}, fixture,
                                          partial, self.fail, preflight=False)

    def test_wrapping_edits_are_independent_in_a_group(self):
        direct = harness.certify_signed
        original = ["$a + $b >>> 0;", "$a - $b >>> 0;", "($a & 65535) * $b + (($a >>> 16) * $b << 16) >>> 0;"]
        replacements = ["$a - $b >>> 0;", "$a + $b >>> 0;", "($a & 65535) * $b + (($a >>> 16) * $b << 15) >>> 0;"]
        group, = harness.selected_fixtures(["SignedWrapping"])
        for i, fn in enumerate(group[4]):
            expected = original.copy()
            expected[i] = replacements[i]
            self.assertEqual(direct.edit(fn, "\n".join(original)), "\n".join(expected))

    def test_unique_edits_and_proof_reports(self):
        direct = harness.certify_signed
        for fn, (old, new) in direct.EDITS.items():
            self.assertEqual(direct.edit(fn, old), new)
            for ambiguous in ("", old + old):
                with self.assertRaisesRegex(AssertionError, "expected one"):
                    direct.edit(fn, ambiguous)
            proof, expected = direct.certificate(ROOT / "tools/signed_words", [fn], False)
            self.assertIn(f'include_str "{fn}.mjs"', proof)
            self.assertIn(f"{fn}.refutes Actual.program Wrong_{fn}.program", proof)
            reports = [f"'SignedCheck.{name}' {direct.AXIOMS}" for name in
                       ("Actual.parsed", f"Wrong_{fn}.parsed", f"checked_{fn}", f"guards_{fn}", f"refused_{fn}")]
            self.assertEqual(expected, reports)
            for invalid in [reports[:-1], reports[::-1], [*reports[:-1], "'refused' depends on axioms: [sorryAx]"]]:
                result = subprocess.CompletedProcess([], 0, "\n".join(invalid), "")
                with self.assertRaisesRegex(AssertionError, "unexpected Lean"):
                    direct.check_reports(result, expected, fn)


class PhfDisplaceTests(unittest.TestCase):
    module = harness.certify_displace
    js = ("($a & 65535) * $b + (($a >>> 16) * $b << 16) >>> 0;\n"
          "$c + $d >>> 0;\n$e + $f >>> 0;\n")
    cases = ["low", "high", "offset", "sum", "wrap"]

    def test_external_trait_identity_and_typed_arguments(self):
        rust = "core::num::wrapping::Wrapping<u32>"
        lean = "core.num.wrapping.Wrapping Std.U32"
        declarations = "open DisplaceModel\n" + "".join(
            f'@[rust_fun\n  "core::num::wrapping::{{core::ops::arith::{op}<{rust}, {rust}, {rust}>}}::{op.lower()}"]\n'
            f"axiom\n  {method}\n  :\n  {lean} → {lean} →\n    Result ({lean})\n"
            for op, method in self.module.METHODS.items())
        self.module.validate_external(declarations)
        for bad in ("", declarations + "axiom\n  another : Bool",
                    declarations.replace("arith::Mul", "arith::Add"),
                    declarations.replace("Insts.CoreOpsArithAdd", "Insts.CoreOpsArithSub"),
                    declarations.replace("<u32>", "<u64>", 1),
                    declarations.replace("Std.U32", "Std.U64", 1)):
            with self.subTest(bad=bad), self.assertRaisesRegex(AssertionError, "external Wrapping"):
                self.module.validate_external(bad)

    def test_each_mutation_has_one_required_site(self):
        edits = dict(self.module.edits(self.js))
        self.assertEqual(list(edits), self.cases)
        self.assertEqual(edits["low"], self.js.replace("65535", "65534"))
        self.assertEqual(edits["high"], self.js.replace("<< 16", "<< 15"))
        self.assertEqual(edits["offset"], self.js.replace("+ $d", "- $d"))
        self.assertEqual(edits["sum"], self.js.replace("+ $f", "- $f"))
        self.assertEqual(edits["wrap"], self.js.replace("$f >>> 0", "$f"))
        for site in (" & 65535)", " << 16)", "$e + $f >>> 0;"):
            for stale in (self.js.replace(site, ""), self.js + site):
                with self.subTest(stale=stale), self.assertRaises(AssertionError):
                    list(self.module.edits(stale))

    def test_preserves_registry_files_and_binds_every_mutation(self):
        out = Path(self.enterContext(tempfile.TemporaryDirectory()))
        raw = out / "raw"
        raw.mkdir()
        for suffix, text in ((".llbc", "original"), (".mjs", self.js), (".d.mts", "declarations")):
            (raw / f"phf_shared{suffix}").write_text(text)
        fixture, = harness.selected_fixtures(["PhfDisplace.displace"])
        self.assertEqual(fixture, self.module.FIXTURE)
        for preflight in (True, False):
            dest = out / str(preflight)
            with self.subTest(preflight=preflight), patch.object(self.module, "check") as check:
                harness.certify_registry(ROOT, "bundle", dest, "emitter", {}, "driver", fixture,
                                         probe=object() if preflight else None, registry=lambda: raw)
                folder = dest / "PhfDisplace"
                check.assert_called_once_with(ROOT, "bundle", folder, harness.run, harness.kernel,
                                              preflight=preflight)
                self.assertEqual((folder / "PhfDisplace.llbc").read_text(), "original")
                self.assertEqual((folder / "phf_shared.mjs").read_text(), self.js)
                self.assertEqual((folder / "phf_shared.d.mts").read_text(), "declarations")
                self.assertEqual((raw / "phf_shared.llbc").read_text(), "original")
        source = ROOT / "tools/phf-displace"
        _, names = self.module.certificate(source, self.cases, True)
        self.assertEqual(names, self.cases)
        proof, reports = self.module.certificate(source, self.cases, False)
        self.assertEqual(proof.count("include_str"), 1 + len(self.cases))
        for case in self.cases:
            self.assertIn(f'include_str "{case}.mjs"', proof)
            self.assertIn(f"refutes Actual.program Wrong_{case}.program", proof)
            self.assertIn(f"'DisplaceCheck.refused_{case}' {self.module.AXIOMS}", reports)


class OxcHintTests(unittest.TestCase):
    def setUp(self):
        self.out = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.module = harness.certify_oxc_hints

    def test_external_model_rejects_changed_or_extra_contracts(self):
        for i, template in enumerate(("", self.module.EXTERNAL.replace("Unit", "Bool"),
                                      self.module.EXTERNAL + "\naxiom extra : Result Bool")):
            def translate(cmd):
                folder = Path(cmd[cmd.index("-dest") + 1])
                (folder / "FunsExternal_Template.lean").write_text(template)
            out = self.out / str(i)
            out.mkdir()
            with self.subTest(template=template), self.assertRaisesRegex(AssertionError, "external Rust"):
                self.module.prepare(self.out, ROOT / "tools/oxc-hints", out, translate, None)

    @staticmethod
    def branch(index, indent="\t"):
        value = f"$s{index}_value"
        return (f"{indent}const $s{index - 1}_value = void 0;\n"
                f"{indent}const {value} = $s{index - 3}_argument;\n"
                f"{indent}return {value};\n")

    def test_both_profiles_change_only_the_selected_cold_return(self):
        for first, second, indent in ((12, 20, "\t"), (7, 16, "\t\t")):
            a, b = self.branch(first, indent), self.branch(second, indent)
            hot = "return $s8_value;\n"
            with self.subTest(first=first):
                edits = list(self.module.edits(hot + a + b, ["likely", "unlikely"]))
                self.assertEqual(edits, [
                    ("likely", "false", hot + a.replace(f"return $s{first}_value;", "return true;") + b),
                    ("unlikely", "true", hot + a + b.replace(f"return $s{second}_value;", "return false;")),
                ])
                for bad in (a, a + b + a, a + b.replace("return $s", "return $s9")):
                    with self.assertRaisesRegex(AssertionError, "one cold branch"):
                        list(self.module.edits(bad, ["likely"]))

    def test_selected_export_replays_the_full_module_and_only_its_own_mutation(self):
        raw = self.out / "original"
        raw.mkdir()
        (raw / "oxc-hints.llbc").write_text("original")
        module = self.branch(12) + self.branch(20)
        (raw / "oxc-hints.mjs").write_text(module)
        (raw / "oxc-hints.d.mts").write_text("declarations")

        def run(command, env):
            self.assertEqual(command[-2].read_bytes(), (raw / "oxc-hints.mjs").read_bytes())
            self.assertEqual(command[-1].read_text(), module.replace("return $s20_value;", "return false;"))
            return subprocess.CompletedProcess(command, 0, "[]\n[unlikely true]\n", "")

        fixture, = harness.selected_fixtures(["OxcHints.unlikely"])
        with patch.object(self.module, "prepare", return_value={}), patch.object(harness, "run", run):
            result = harness.certify_registry(ROOT, self.out, self.out, "emitter", {}, "driver",
                                               fixture, probe=object(), registry=lambda: raw)
        self.assertEqual(result, {"fixture": "OxcHints", "exports": ["unlikely"],
                                  "mutations": [["unlikely", "cold branch at true"]]})
        self.assertEqual((raw / "oxc-hints.llbc").read_text(), "original")
        self.assertEqual((self.out / "OxcHints/OxcHints.llbc").read_text(), "original")
        self.assertFalse((self.out / "OxcHints/likely").exists())

    def test_refutation_is_specific_to_one_parsed_entry_and_input(self):
        proof = self.out / "Broken.lean"
        prop = 'decide (HintCheck.observed "likely" false = some false) = true'
        error = (f"{proof}:40:12: error: (kernel) application type mismatch id (Eq.refl true) "
                 f"argument has type true = true but function has type {prop} → {prop}")
        expected = "\n".join([*self.module.PARSE, error])
        result = subprocess.CompletedProcess([], 1, expected, "")
        self.module.refutation(result, proof, 40, "likely", "false")
        for changed in (error, expected.replace('"likely"', '"unlikely"'),
                        expected.replace("false", "true"), expected.replace(":40:", ":41:")):
            result.stdout = changed
            with self.assertRaisesRegex(AssertionError, "failed cold-branch"):
                self.module.refutation(result, proof, 40, "likely", "false")


class VsimdTests(unittest.TestCase):
    """The table certificate consumes both *actual* target extractions."""
    js = "if ($s5_value > 255) {}\n\t\t0,\n\t\t1,\n$s8_table[$s7_argument]\n"

    def setUp(self):
        self.out = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.original = self.out / "original"
        self.original.mkdir()
        for suffix in ("", "-wasm"):
            base = self.original / f"vsimd{suffix}"
            base.with_suffix(".llbc").write_text("input" + suffix)
            base.with_suffix(".mjs").write_text(self.js)
            base.with_suffix(".d.mts").write_text("declarations")
        self.module = harness.certify_vsimd

    def exercise(self, fault=None, *, preflight=False):
        def run(cmd, env=None):
            if cmd[0] == self.out / "aeneas":
                wasm = cmd[-1].parent.name == "wasm"
                self.assertEqual(cmd[-1].read_text(), "input-wasm" if wasm else "input")
                cmd[-1].with_suffix(".lean").write_text("other model" if wasm and fault == "model" else "model")
                return subprocess.CompletedProcess(cmd, 0)
            self.assertIn("--run", cmd)
            self.assertEqual(cmd[-4].read_text(), self.js)
            self.assertEqual([p.read_text() for p in cmd[-3:]], [s for _, s, _ in self.module.edits(self.js)])
            errors = [[], [255], [48], [*range(48, 58), *range(65, 71), *range(97, 103)]]
            if fault == "preflight":
                errors[-1].pop()
            output = "".join(json.dumps(e, separators=(",", ":")) + "\n" for e in errors)
            return subprocess.CompletedProcess(cmd, 0, output, "")

        def kernel(env, out, proof, *, module=None):
            vs = self.module
            if proof.stem == "Broken":
                self.assertNotEqual(proof.with_name("vsimd.mjs").read_text(), self.js)
                witness = 255 if proof.parent.name == "edit0" else 48
                if fault == "witness":
                    witness += 1
                prop = f"decide (VsimdCheck.checkByte {witness} = true) = true"
                msg = ("(kernel) application type mismatch id (Eq.refl true) "
                       f"argument has type true = true but function has type {prop} → {prop}")
                line = len(proof.read_text().splitlines())
                output = "\n".join([*vs.PARSE, f"{proof}:{line}:1: error: {msg}"])
                if fault == "parse":
                    output = output.replace(vs.PARSE[-1], "missing parser proof")
                return subprocess.CompletedProcess([], 0 if fault == "survived" else 1, output, "")
            reports = {"VsimdHex": [], "HexProof": vs.TABLE,
                       "CheckedModule": vs.PARSE, "Unhex": vs.CORRESPONDENCE}[proof.stem]
            if proof.stem == "Unhex" and fault == "axioms":
                reports = ["'VsimdCheck.unhex_correct' depends on axioms: [sorryAx]"]
            return subprocess.CompletedProcess([], 0, "\n".join(reports), "")

        trial = Path(self.enterContext(tempfile.TemporaryDirectory(dir=self.out)))
        fixture, = harness.selected_fixtures(["VsimdHex.unhex"])
        with patch.object(harness, "run", run), patch.object(harness, "kernel", kernel):
            result = harness.certify_registry(ROOT, self.out, trial, "emitter", {}, "driver", fixture,
                                               probe=object() if preflight else None, registry=lambda: self.original)
        self.assertEqual(result, {"fixture": "VsimdHex", "exports": ["unhex"], "mutations": [
            ["unhex", "strict guard"], ["unhex", "wrong digit"], ["unhex", "constant index"]]})
        self.assertEqual((self.original / "vsimd.llbc").read_text(), "input")
        self.assertEqual((self.original / "vsimd-wasm.llbc").read_text(), "input-wasm")

    def test_both_widths_and_every_expected_disagreement(self):
        self.exercise()
        self.exercise(preflight=True)
        with self.assertRaisesRegex(AssertionError, "unhex preflight"):
            self.exercise("preflight", preflight=True)

    def test_target_mismatch_and_stale_anchor_fail_before_proof(self):
        for suffix in (".mjs", ".d.mts"):
            path = self.original / f"vsimd-wasm{suffix}"
            old = path.read_text()
            path.write_text(old + "!")
            with self.assertRaisesRegex(AssertionError, "differing target artifacts"):
                self.exercise()
            path.write_text(old)
        with self.assertRaisesRegex(AssertionError, "differing target models"):
            self.exercise("model")
        for js in ("", self.js * 2):
            with self.assertRaisesRegex(AssertionError, "unique unhex"):
                list(self.module.edits(js))

    def test_missing_proof_wrong_witness_or_unrelated_failure_is_not_evidence(self):
        for fault in ("axioms", "witness", "parse", "survived"):
            with self.subTest(fault=fault), self.assertRaises(AssertionError):
                self.exercise(fault)


class PreflightTests(unittest.TestCase):
    def setUp(self):
        self.base = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.root = self.base / "units"
        self.group = harness.certificate_preflight.Group(harness.BYTE_MUTATIONS)
        self.output = self.enterContext(contextlib.redirect_stdout(io.StringIO()))

    def run_cli(self, results="ok\nparse\nmismatch\nguard\n", *, driver=None):
        args = ["fixtures", str(ROOT), "bundle", str(self.root), "compact", "llbc",
                "--preflight", *(["--lake-driver", str(driver)] if driver else []), "--only", "ByteEmpty.byte_empty"]
        source = ('function $guard($x) { if (!($x instanceof Uint8Array) || $x.length > 0xffffffff) {\n'
                  'throw new TypeError("Expected a Rust byte slice"); } }\n'
                  'const $n = $x.length; const $z = 0; const $b = $n === $z; return $b;')
        invoked = []

        def prepare(*positional, **kwargs):
            self.assertTrue(kwargs["preflight"])
            self.assertEqual(kwargs["start_from"], "byte_empty")
            folder = positional[4]
            folder.mkdir(parents=True)
            return folder / "ByteEmpty.llbc", {}

        def run(command, env=None):
            if command[0] == Path("llbc"):
                command[2].write_text(source)
                return
            self.assertEqual(command[0], "lean")
            invoked.append(command)
            if "--preflight" in command:
                row, = json.loads(command[-1].read_text())
                self.assertEqual(row[0], "Model0")
                self.assertEqual(row[2], "byte_emptyArtifact")
                self.assertEqual(row[-3], "byte_empty.mjs")
                Path(row[1]).write_text("def Model0.probe := fun _ _ => \"ok\"\n")
                return subprocess.CompletedProcess(command, 0, "", "")
            self.assertEqual(command[-2].name, "Preflight.lean")
            imports = re.findall(r"^import (\S+)$", command[-2].read_text(), re.M)
            self.assertEqual(set(imports), {"JsCoreParse", "AeneasJsCoreCheck", "Lean.Data.Json"})
            checks = json.loads(command[-1].read_text())
            self.assertEqual(len(checks), 5)
            self.assertEqual([c["model"] for c in checks], [0] * 5)
            texts = [Path(c["path"]).read_text() for c in checks]
            self.assertEqual(len(set(texts)), 5)
            self.assertEqual(texts[0], source)
            self.assertIn("function $guard($x, $x)", texts[1])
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
        self.run_cli("ok\nparse\nmismatch\nmismatch\nsymbolic\n")
        self.assertIn("Preflight passed for 1 exports and 4 edits or controls", self.output.getvalue())
        self.assertNotIn("exports certified", self.output.getvalue())

    def test_direct_preflight_reports_and_checks_its_own_edits(self):
        args = ["fixtures", str(ROOT), "bundle", str(self.root), "compact", "llbc",
                "--preflight", "--only", "OxcHints"]
        row = {"fixture": "OxcHints", "exports": ["likely", "unlikely"],
               "mutations": [["likely", "cold false"], ["unlikely", "cold true"]]}
        with patch.dict(os.environ, {"VETCH_AENEAS_FIXTURE_WORKERS": "1"}), patch.object(sys, "argv", args), \
                patch.object(harness, "certify_fixture", return_value=row), patch.object(harness, "stage_driver"), \
                patch.object(harness.certificate_preflight, "evaluate") as scalar:
            harness.main()
            self.assertIn("Direct preflight OxcHints passed for 2 exports and 2 edits", self.output.getvalue())
            self.assertNotIn("exports certified", self.output.getvalue())
            row["mutations"].pop()
            with self.assertRaisesRegex(AssertionError, "incomplete direct preflight"):
                harness.main()
            scalar.assert_not_called()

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
            self.run_cli("ok\nparse\nmismatch\nmismatch\nsymbolic\n", driver=driver)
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
        selectors = ["ConstItems.max_distance", "VecMacro.empty", "Moves.minus", "Branching.equal_bool",
                     "Moves.keep", "VecMacro.list", "Branching", "Moves.minus", "Branching"]
        full = {f[0]: f for f in harness.GROUPS}
        all_exports = [f"{name}.{fn}" for name, fixture in full.items() for fn in fixture[4]]
        expected = [("Moves", ["keep", "minus"]), ("Branching", full["Branching"][4]),
                    ("VecMacro", ["list", "empty"]), ("ConstItems", ["max_distance"])]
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
                                ("ConstItems.max_distance", "max_distance"),
                                ("CompareNotUsize.ge_usize", "ge_usize"),
                                ("CompareNotUsize.gt_usize", "gt_usize"),
                                ("ByteIndex.read_byte", "read_byte")):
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
