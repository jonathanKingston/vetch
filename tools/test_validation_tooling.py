"""Fast orchestration/failure/cache tests; no compiler job or network required."""
import argparse
from contextlib import ExitStack, redirect_stdout, redirect_stderr
import hashlib
from html.parser import HTMLParser
import io
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import certify_aeneas_units as units
import ci_areas
import test_browser_guards_mutants as guards
import test_counter_validation as counter
import validate
import verify
import verify_shared_counter
import verify_compact_scanner
from validation_timing import Timings


class AeneasUnitTests(unittest.TestCase):
    def test_generic_default_edits_skip_only_unchanged_or_known_equivalent_edits(self):
        source = "v1 = $add(v2, 1); if (v3) { v4 = 7; } v5 = (v3 ? v6 : v6);"
        for fn in ("sides_total", "swapped_left", "swapped_flag"):
            edits = dict(units.default_edits("DefaultGenerics", fn, source))
            self.assertEqual(set(edits), {"condition negated", "literal changed"})
        for group, fn in (("DefaultGenerics", "pick_u32"), ("Other", "swapped_left")):
            edits = dict(units.default_edits(group, fn, source.replace(": v6", ": v7")))
            self.assertIn("checked add dropped", edits)
            self.assertIn("chosen arms swapped", edits)
            self.assertTrue(all(edit != source.replace(": v6", ": v7") for edit in edits.values()))

    def test_dispatch_requires_both_the_equivalent_and_active_edits(self):
        text = "const $slot = 0xffffffff;"
        self.assertEqual(units.equivalent_dispatch_edit(text), "const $slot = 0xfffffffe;")
        self.assertEqual(re.sub(*units.DISPATCH_ACTIVE, text), "const $slot = 0x8;")
        for other in ("", text + text, "const $first = 0x7;" + text):
            with self.assertRaisesRegex(AssertionError, "one Completed discriminant"):
                units.equivalent_dispatch_edit(other)

    def test_generic_field_and_sum_mutations_preserve_distinct_formals(self):
        for value, other in (("$a", "$b"), ("$b", "$a")):
            text = "function $x_block($a, $b) {\n  return " + value + ";\n}"
            changed = re.sub(*units.MUTATIONS["returned field swapped"], text, count=1)
            self.assertEqual(changed, text.replace("return " + value, "return " + other))
        helper = "function $x_checkedAddU32($a, $b) { return $a + $b; }\n"
        call = "const $v = $x_checkedAddU32($a, $b);"
        changed = re.sub(*units.MUTATIONS["sum operand changed"], helper + call, count=1)
        self.assertEqual(changed, helper + "const $v = $x_checkedAddU32($a, 17);")

    def test_nested_loop_edits_are_required(self):
        source = "v4 = $gt(v5, 0); if (v4) { v11 = $add(v10, 1); v12 = $sub(v6, 1); }"
        edits = dict(units.default_edits("DefaultLoops", "nested", source))
        for name, before, after in [
            ("loop bound", "$gt(v5, 0)", "$gt(v5, 1)"),
            ("step changed", "$sub(v6, 1)", "$sub(v6, 2)"),
            ("checked add dropped", "$add(v10, 1)", "v10"),
            ("condition negated", "if (v4)", "if (!v4)"),
        ]:
            with self.subTest(name=name):
                self.assertEqual(edits[name], source.replace(before, after))
                with self.assertRaisesRegex(AssertionError, name):
                    units.default_edits("DefaultLoops", "nested", source.replace(before, ""))

    def test_u8_arithmetic_requires_both_steps_in_compositions(self):
        bound = "if (value > 255) throw new Error"
        sub = "v4 = $sub(v2, v1);"
        for fn, text in [("add_u8", bound), ("sub_u8", sub), ("spread_u8", bound + sub)]:
            edits = dict(units.default_edits("U8Ops", fn, text))
            for name, before, after in [("u8 add bound widened", bound, bound.replace("255", "256")),
                                        ("u8 subtraction made addition", sub, sub.replace("$sub", "$add"))]:
                if before in text:
                    with self.subTest(fn=fn, name=name):
                        self.assertEqual(edits[name], text.replace(before, after))
                        with self.assertRaisesRegex(AssertionError, name):
                            units.default_edits("U8Ops", fn, text.replace(before, ""))

    def test_iterator_mutations_change_calls_and_require_their_targets(self):
        helpers = ("function $u32_div(left, right) { return Math.floor(left / right); }\n"
                   "function $u32_rem(left, right) { return left % right; }\n")
        body = "v1 = 0; if (v2) { v3 = $u32_rem(v4, 2); }"
        division = "v5 = $u32_div(v6, 2);"
        source = helpers + body + division
        for fn, program in [("classify", source), ("halves", source + "v0 = v2; return v0;\n}"),
                            ("parity_code", helpers + body)]:
            with self.subTest(fn=fn):
                edits = dict(units.default_edits("Iterators", fn, program))
                self.assertEqual(edits["remainder made division"], program.replace("$u32_rem(v4", "$u32_div(v4"))
                if fn == "parity_code":
                    self.assertNotIn("division made remainder", edits)
                else:
                    self.assertEqual(edits["division made remainder"], program.replace("$u32_div(v6", "$u32_rem(v6"))
                    with self.assertRaisesRegex(AssertionError, "division made remainder"):
                        units.default_edits("Iterators", fn, program.replace(division, ""))
                with self.assertRaisesRegex(AssertionError, "remainder made division"):
                    units.default_edits("Iterators", fn, program.replace("$u32_rem(v4", "$u32_div(v4"))

    def test_driver_must_certify_the_selected_export(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            marker = "Aeneas exports certified: 1 (flip); not certified: 0.\n"
            for status, text in [(1, marker), (-9, marker), (0, marker.replace("flip", "other")),
                                 (0, marker)]:
                with self.subTest(status=status, text=text), patch.object(
                        units, "run", return_value=subprocess.CompletedProcess([], status, text, "")):
                    with self.assertRaisesRegex(AssertionError, "certificate generation failed"):
                        units.driver(out, {}, out, "flip", out / "flip.mjs")

    def test_default_mutation_certifies_fresh_imports_and_preserves_positive_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            js, runtime, proof = out / "flip.mjs", out / "scalar.mjs", out / "Gflip.lean"
            js.write_text("original")
            runtime.write_bytes(b"runtime\n")
            proof.write_text("positive")

            def fake_run(cmd, env, check):
                self.assertFalse(check)
                if "--run" in cmd:
                    self.assertIn("--direct-kernel", cmd)
                    spec, edited, include, scalar, copy, scalar_include = cmd[-6:]
                    self.assertEqual((spec, include, scalar, scalar_include),
                                     ("flip.mjs", "flip.mjs", "./scalar.mjs", "scalar.mjs"))
                    self.assertNotEqual(edited.parent, out)
                    self.assertEqual(edited.read_text(), "changed")
                    self.assertEqual(copy, edited.with_name("scalar.mjs"))
                    self.assertEqual(copy.read_bytes(), runtime.read_bytes())
                    edited.with_name(proof.name).write_text(
                        "theorem e0_flip_checks : AeneasJsCoreCheck.chkTop tab\n"
                        "    args = true := by\n  decide_closed_kernel\n")
                    return subprocess.CompletedProcess(cmd, 0, "Aeneas exports certified: 1 (flip); not certified: 0.\n", "")
                cert = cmd[-1]
                self.assertNotEqual(cert.parent, out)
                message = (f"{cert}:3:2: error: (kernel) application type mismatch\n"
                           "  id (Eq.refl true)\nargument has type\n  true = true\n"
                           "but function has type\n  decide (AeneasJsCoreCheck.chkTop tab args = true) = true\n")
                return subprocess.CompletedProcess(cmd, 1, message, "")

            args = (out, {}, out, "edit", "flip", js, "original", "changed", [("./scalar.mjs", runtime)])
            with patch.object(units, "run", side_effect=fake_run), redirect_stdout(io.StringIO()):
                units.refuted(*args)
            with patch.object(units, "run", return_value=subprocess.CompletedProcess([], -9, "", "")):
                with self.assertRaisesRegex(AssertionError, "certificate generation failed"):
                    units.refuted(*args)
            self.assertEqual(js.read_text(), "original")
            self.assertEqual(runtime.read_bytes(), b"runtime\n")
            self.assertEqual(proof.read_text(), "positive")
            self.assertEqual(set(out.iterdir()), {js, runtime, proof})

    def test_add_mutation_changes_the_call_and_keeps_the_helper(self):
        helper = "function $s0_checkedAddU32($x, $y) { return $x + $y; }\n"
        call = "const $z = $s0_checkedAddU32($a, $b);"
        pattern, replacement = units.MUTATIONS["sum operand changed"]
        self.assertEqual(re.sub(pattern, replacement, helper + call, count=1),
                         helper + "const $z = $s0_checkedAddU32($a, 17);")

    def test_duplicate_formal_needs_exact_parser_failure_and_no_certificate(self):
        diagnostic = "Aeneas translation validation rejected the JavaScript modules: they do not parse as JsCore.\n"
        text = ("function $s0_checkedAddU32($x, $y) { return $x + $y; }\n"
                "const $z = $s0_checkedAddU32($a, $b);")
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            js = out / "add.mjs"
            js.write_text(text)

            def check(rc, stdout="", stderr=diagnostic, partial=False):
                def invoke(root, env, folder, fn, edited, imports):
                    self.assertEqual(imports, [])
                    self.assertNotEqual(edited.parent, out)
                    self.assertEqual(edited.read_text(), text.replace("$x, $y", "$x, $x"))
                    cert = edited.with_name("Gadd.lean")
                    if partial:
                        cert.write_text("partial")
                    return subprocess.CompletedProcess([], rc, stdout, stderr), cert
                with patch.object(units, "invoke_driver", side_effect=invoke), redirect_stdout(io.StringIO()):
                    units.reject_duplicate_formal(out, {}, out, "add", js, text)

            check(1)
            for args in [(0,), (-9,), (124,), (1, "", "parse error"), (1, "noise"),
                         (1, "", diagnostic + "out of memory"), (1, "", diagnostic, True)]:
                with self.subTest(args=args), self.assertRaises(AssertionError):
                    check(*args)
            self.assertEqual(list(out.iterdir()), [js])
            self.assertEqual(js.read_text(), text)

    def test_record_guard_refutation_can_wrap_before_sym_export(self):
        # A dropped field guard can refute both claims. Lean wraps the
        # symbolic export after Tree.canon for the longer record type.
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Gdifference.lean"
            cert.write_text("theorem e0_difference_computes :\n"
                            "    stmt := by\n  decide_closed_kernel\n"
                            "theorem e0_difference_checks : AeneasJsCoreCheck.chkTop tab\n"
                            "    args = true := by\n  decide_closed_kernel\n")
            prefix = ("2: error: (kernel) application type mismatch\n"
                      "  id (Eq.refl true)\nargument has type\n  true = true\n"
                      "but function has type\n  decide\n        (")
            computes = (f"{cert}:3:{prefix}Option.map Tree.canon\n"
                        '            (symExport 1000 program "difference.mjs" "difference" '
                        '[Ty.obj [("w", FTy.u32), ("h", FTy.u32)]]) = some e0_difference_tree.canon) = true\n')
            checks = f"{cert}:6:{prefix}AeneasJsCoreCheck.chkTop tab args = true) = true\n"

            def check(text):
                result = subprocess.CompletedProcess([], 1, text, "")
                units.require_kernel_refusal(result, cert, "argument guard dropped")

            check(computes + checks)
            check(computes.replace("canon\n            ", "canon "))
            for bad in (computes.replace("symExport", "symExportOther"),
                        computes.replace("Tree.canon", "Tree.other"),
                        computes.replace("canon\n", "canon\nunexpected\n"),
                        computes.replace(":3:2:", ":6:2:"), computes + "out of memory\n"):
                with self.subTest(message=bad), self.assertRaises(AssertionError):
                    check(bad + checks)

    def test_only_translation_failures_count(self):
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Gflip.lean"
            cert.write_text("theorem e0_flip_checks : AeneasJsCoreCheck.chkTop tab\n"
                            "    args = true := by\n  decide_closed_kernel\n")
            error = (f"{cert}:3:2: error: (kernel) application type mismatch\n"
                     "  id (Eq.refl true)\nargument has type\n  true = true\n"
                     "but function has type\n  decide (AeneasJsCoreCheck.chkTop tab args = true) = true\n")
            def check(code, message, stderr=""):
                units.require_kernel_refusal(subprocess.CompletedProcess([], code, message, stderr),
                                             cert, "flip")
            check(1, error)
            with self.assertRaises(AssertionError):
                check(1, error, "excessive memory consumption detected at 'interpreter'")
            for code, message in [
                (0, error), (-9, error), (124, error), (1, error + "out of memory"),
                (1, error.replace("chkTop", "chkT")), (1, error.replace("chkTop", "chkTopExtra")),
                (1, error.replace("chkTop", "other")), (1, error.replace("Eq.refl true", "Eq.refl false")),
                (1, error.replace("AeneasJsCoreCheck.chkTop", "Option.map Tree.canon (symExport)")),
                (1, error.replace(":3:2:", ":1:2:")), (1, error.replace("Gflip", "Other")),
                (1, error + f"{cert}:5:2: error: unrelated\n"),
            ]:
                with self.subTest(code=code, message=message), self.assertRaises(AssertionError):
                    check(code, message)

    def test_only_the_selected_record_claim_can_reject_a_mutation(self):
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Gsum.lean"
            cert.write_text("theorem e0_sum_record :\n    e0_sum_valid = true := by\n  decide_closed_kernel\n")
            error = (f"{cert}:3:2: error: (kernel) application type mismatch\n"
                     "  id (Eq.refl true)\nargument has type\n  true = true\nbut function has type\n"
                     "  decide (e0_sum_valid = true) = true → decide (e0_sum_valid = true) = true\n")

            def check(status, text, name="sum"):
                result = subprocess.CompletedProcess([], status, text, "")
                units.require_kernel_refusal(result, cert, "wrong field", field=name)

            check(1, error)
            for status, text, name in [
                    (1, error.replace("e0_sum_valid", "e0_other_valid", 1), "sum"),
                    (1, error.replace("true = true", "false = true"), "sum"),
                    (0, error, "sum"), (-9, error, "sum"), (124, error, "sum"),
                    (1, error, "offset"), (1, error + "out of memory", "sum"),
                    (1, error.replace("e0_sum_valid", "e0_offset_valid"), "sum"),
                    (1, error.replace(":3:2:", ":2:2:"), "sum"),
                    (1, error + f"{cert}:6:2: error: unknown constant\n", "sum")]:
                with self.subTest(status=status, text=text, name=name), self.assertRaises(AssertionError):
                    check(status, text, name)

    def test_text_move_requires_refutation_of_the_selected_export(self):
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Gkeep.lean"
            cert.write_text("theorem e0_keep_move : (JsCore.TextMove.check\n"
                            '    program "keep.mjs" "keep").isSome = true := by\n  decide +kernel\n')
            error = (f"{cert}:3:2: error: Tactic `decide` proved that the proposition\n"
                     '  (TextMove.check program "keep.mjs" "keep").isSome = true\nis false\n')

            def check(status, text, name="keep"):
                result = subprocess.CompletedProcess([], status, text, "")
                units.require_kernel_refusal(result, cert, "missing guard", move=name)

            check(1, error)
            for status, text, name in [(0, error, "keep"), (-9, error, "keep"), (124, error, "keep"),
                                       (1, error, "other"), (1, error, None),
                                       (1, error.replace("keep.mjs", "other.mjs"), "keep"),
                                       (1, error.replace("is false", "is true"), "keep"),
                                       (1, error + "(kernel) excessive memory consumption detected", "keep"),
                                       (1, error + f"{cert}:1:2: error: unrelated", "keep")]:
                with self.subTest(status=status, text=text, name=name), self.assertRaises(AssertionError):
                    check(status, text, name)

    def test_missing_slice_guard_requires_the_guard_claim(self):
        with tempfile.TemporaryDirectory() as tmp:
            cert = Path(tmp) / "Ghead.lean"
            cert.write_text("theorem e0_head_guard : AeneasJsCoreCheck.guardedLiteral\n"
                            "    e0_head_tree 0 = true := by\n  decide +kernel\n")
            error = (f"{cert}:3:2: error: Tactic `decide` proved that the proposition\n"
                     "  AeneasJsCoreCheck.guardedLiteral e0_head_tree 0 = true\nis false\n")

            def check(status, text, guard="head"):
                result = subprocess.CompletedProcess([], status, text, "")
                units.require_kernel_refusal(result, cert, "missing guard", guard=guard, require_guard=True)

            check(1, error)
            for status, text, name in [(0, error, "head"), (-9, error, "head"), (124, error, "head"),
                                       (1, error, "wrong"), (1, error, None),
                                       (1, error + "out of memory", "head"),
                                       (1, error.replace("guardedLiteral", "chkT"), "head")]:
                with self.subTest(status=status, text=text, name=name), self.assertRaises(AssertionError):
                    check(status, text, name)


class GuardMutationTests(unittest.TestCase):
    def test_only_completed_guard_disagreement_counts(self):
        marker = "GUARD_MODEL_MISMATCH\n"
        result = subprocess.CompletedProcess
        self.assertTrue(guards.caught(result([], 3, marker, ""), "mutant"))
        self.assertFalse(guards.caught(result([], 0, "", ""), "survivor"))
        for status, out, err in [
            (1, "", "lean check-guards failed"), (1, "", "SyntaxError"), (124, marker, ""),
            (-9, marker, ""), (137, "", "out of memory"), (3, "", ""),
            (3, marker, "unexpected error"), (3, marker + marker, ""),
        ]:
            with self.subTest(status=status, out=out, err=err), self.assertRaisesRegex(
                    SystemExit, "guard comparison failed for mutant"):
                guards.caught(result([], status, out, err), "mutant")


class CounterSchedulingTests(unittest.TestCase):
    def test_serial_mutations_run_once_in_order_with_original_files(self):
        for build, count in (("core", 13), ("llbc", 16)):
            with self.subTest(build=build):
                self.check_serial_mutations(build, count)

    def check_serial_mutations(self, build, count):
        labels = [*counter.BUILDS[build]["changes"], "trailing", "duplicate"]
        self.assertEqual(len(labels), count)
        mutations = {name: object() for name in labels}
        seen = []

        def check(name, files):
            self.assertIs(files, mutations[name])
            seen.append(name)
            return "parser" if name == "duplicate" else "kernel"

        with patch.object(counter, "ThreadPoolExecutor", wraps=counter.ThreadPoolExecutor) as pool:
            log = io.StringIO()
            with redirect_stdout(log):
                outcomes = counter.run_mutations(build, mutations, check)
        lines = [line for label in labels for line in (
            f"{build} mutation {label}: start",
            f"{build} mutation {label}: rejected by {outcomes[label]}",
        )]
        self.assertEqual(log.getvalue().splitlines(), lines)
        pool.assert_called_once_with(max_workers=1)
        self.assertEqual(seen, labels)
        self.assertEqual(list(outcomes), labels)
        self.assertEqual(outcomes["duplicate"], "parser")
        self.assertEqual(outcomes["bound"], "kernel")

    def test_interrupted_counter_is_never_logged_as_rejected(self):
        for error in (subprocess.TimeoutExpired("lean", 600),
                      subprocess.CalledProcessError(-15, "lean"),
                      AssertionError("unexpected diagnostic")):
            def interrupted(name, files):
                raise error

            for build in ("core", "llbc"):
                log = io.StringIO()
                with self.subTest(build=build, error=error), redirect_stdout(log), self.assertRaises(type(error)):
                    counter.run_mutations(build, {"bound": {}}, interrupted)
                self.assertEqual(log.getvalue(), f"{build} mutation bound: start\n")

    def test_other_builds_keep_their_worker_limits(self):
        for build, workers in (("aeneas", 3), ("scanner", 1), ("shared-llbc", 1)):
            with self.subTest(build=build), patch.object(
                    counter, "ThreadPoolExecutor", wraps=counter.ThreadPoolExecutor) as pool:
                self.assertEqual(counter.run_mutations(build, {"a": 1, "b": 2},
                                                      lambda name, files: files), {"a": 1, "b": 2})
                pool.assert_called_once_with(max_workers=workers)


class TodoBrowserSourceTests(unittest.TestCase):
    def test_only_generated_bundle_drives_todo(self):
        # TODO-DEMO.md promises one generated startup module. Keep test.html
        # free to drive the page, and ignore untracked local build products.
        paths = subprocess.check_output(
            ["git", "ls-files", "-z", "--", "browser/todo/", "dist/todo-app.mjs"],
            cwd=validate.ROOT)
        self.assertEqual([os.fsdecode(p) for p in paths.split(b"\0")
                          if p.lower().endswith((b".js", b".mjs", b".cjs"))], [])

        scripts = []
        inline = []

        class Page(HTMLParser):
            in_script = False

            def handle_starttag(self, tag, attrs):
                if tag == "script":
                    self.in_script = True
                    scripts.append([(k, v) for k, v in attrs if k in ("src", "type")])
                if tag == "base" and "href" in dict(attrs):
                    inline.append("redirected bundle base")
                for name, value in attrs:
                    if name.startswith("on") or (value or "").lstrip().lower().startswith("javascript:"):
                        inline.append((tag, name))

            def handle_endtag(self, tag):
                if tag == "script":
                    self.in_script = False

            def handle_data(self, data):
                if self.in_script and data.strip():
                    inline.append(data[:80])

        page = Page()
        page.feed((validate.ROOT / "browser/todo/index.html").read_text(encoding="utf-8"))
        page.close()
        self.assertFalse(page.in_script)
        self.assertEqual(len(scripts), 1)
        self.assertCountEqual(scripts[0], [("src", "../../dist/todo-app.mjs"), ("type", "module")])
        self.assertEqual(inline, [])


class CompactScannerTests(unittest.TestCase):
    def test_only_current_certified_browser_pairs_are_staged(self):
        with tempfile.TemporaryDirectory() as d:
            folder = Path(d)
            out = folder / "proof"
            out.mkdir()
            sha = lambda raw: hashlib.sha256(raw).hexdigest()
            report = {"complete": True, "compilerRevision": "head", "proofRevision": "head",
                      "runtime": {"sha256": sha(bytes(182))}, "routes": {}, "artifacts": {}}
            pins = {}
            for route in ("llbc", "aeneas"):
                directory, count, _ = verify_compact_scanner.ROUTES[route]
                pins[route] = (directory, count, sha(route.encode()))
                parity = out / ("parity-" + route)
                parity.mkdir()
                receipt = {"complete": True, "frontend": route, "publishedFiles": {}}
                for name in verify.SCANNER_PUBLISHED:
                    data = bytes(182) if name == "scalar-add.mjs" else route.encode()
                    (parity / name).write_bytes(data)
                    receipt["publishedFiles"][name] = sha(data)
                    if name in ("scanner.mjs", "scanner.d.mts"):
                        key = name.replace("scanner.", f"scanner-{route}.")
                        (out / key).write_bytes(data)
                        report["artifacts"][key] = {"sha256": sha(data)}
                raw = json.dumps(receipt).encode()
                (parity / "report.json").write_bytes(raw)
                report["artifacts"][f"parity-{route}/report.json"] = {"sha256": sha(raw)}
                report["routes"][route] = {"mutations": list(range(count)), "parity": receipt}

            def stage(revision="head"):
                (out / "report.json").write_text(json.dumps(report))
                target = Path(tempfile.mkdtemp(dir=folder))
                with patch.object(verify_compact_scanner, "ROUTES", pins):
                    return verify_compact_scanner.stage_browser(out, target, revision, verify.SCANNER_PUBLISHED)

            self.assertEqual(stage(), "browser/scanner-unit-llbc-test.html")
            with self.assertRaisesRegex(ValueError, "wrong revision"):
                stage("old")
            edits = report["routes"]["aeneas"]["mutations"]
            lost = edits.pop()
            with self.assertRaisesRegex(ValueError, "mutations"):
                stage()
            edits.append(lost)
            (out / "scanner-llbc.mjs").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "uncertified"):
                stage()
            (out / "scanner-llbc.mjs").write_bytes(b"llbc")
            (out / "parity-aeneas/scanner.mjs").write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "changed aeneas"):
                stage()


class TimingTests(unittest.TestCase):
    def test_success_and_failure_keep_status(self):
        timing = Timings()
        with redirect_stdout(io.StringIO()):
            with timing.stage("ok"):
                pass
            with self.assertRaisesRegex(ValueError, "original"):
                with timing.stage("bad"):
                    raise ValueError("original")
        self.assertEqual([r["status"] for r in timing.records], ["passed", "failed"])
        self.assertTrue(all(r["seconds"] >= 0 for r in timing.records))
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "nested/report.json"
            timing.write(report)
            self.assertEqual(json.loads(report.read_text())["records"], timing.records)

    def test_subprocess_failure_is_not_swallowed(self):
        with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError) as error:
            Timings().run([sys.executable, "-c", "raise SystemExit(7)"], check=True)
        self.assertEqual(error.exception.returncode, 7)

    def test_jsonl_profile_includes_pass_and_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            profile = Path(folder) / "profile.jsonl"
            with patch.dict(os.environ, VALIDATION_PROFILE_JSONL=str(profile)), redirect_stdout(io.StringIO()):
                timing = Timings()
                with timing.stage("pass"):
                    pass
                with self.assertRaises(ValueError):
                    with timing.stage("failure"):
                        raise ValueError("expected")
            rows = [json.loads(line) for line in profile.read_text().splitlines()]
            self.assertEqual([r["status"] for r in rows], ["passed", "failed"])
            self.assertTrue(all(r["schema"] == 1 and r["pid"] == os.getpid() for r in rows))

    def test_command_wrapper_exit_status_and_literal_arguments(self):
        with tempfile.TemporaryDirectory() as folder:
            profile = Path(folder) / "profile.jsonl"
            env = dict(os.environ, VALIDATION_PROFILE_JSONL=str(profile))
            # The marker is a literal argument; the wrapper never invokes a shell.
            marker = str(Path(folder) / "must-not-exist")
            result = subprocess.run([sys.executable, str(validate.ROOT / "tools/validation_timing.py"), "--",
                                     sys.executable, "-c", "import sys; raise SystemExit(7)", f"$(touch {marker})"],
                                    env=env, capture_output=True, text=True)
            self.assertEqual(result.returncode, 7)
            self.assertFalse(Path(marker).exists())
            self.assertEqual(json.loads(profile.read_text())["status"], "failed")

    def test_heartbeat_stops_before_finish_and_preserves_exit(self):
        script = str(validate.ROOT / "tools/validation_timing.py")
        result = subprocess.run(
            [sys.executable, script, "--", sys.executable, "-c",
             "import time; time.sleep(2.1); print('child finished'); raise SystemExit(7)"],
            env=dict(os.environ, VETCH_VERIFY_HEARTBEAT_SECONDS="1"),
            capture_output=True, text=True, timeout=15,
        )
        self.assertEqual(result.returncode, 7)
        lines = result.stdout.splitlines()
        self.assertIn("[validation] running", lines[1])
        self.assertIn("elapsed", lines[1])
        self.assertIn("child finished", lines[2:-1])
        self.assertTrue(lines[-1].startswith("[validation] failed command:"))

    @unittest.skipUnless(os.name == "posix", "Unix signal identity")
    def test_command_wrapper_preserves_signal_identity(self):
        import signal
        for signum in (signal.SIGTERM, signal.SIGKILL):
            with self.subTest(signal=signum):
                result = subprocess.run([sys.executable, str(validate.ROOT / "tools/validation_timing.py"), "--",
                                         sys.executable, "-c", f"import os; os.kill(os.getpid(), {int(signum)})"],
                                        capture_output=True, text=True)
                self.assertEqual(result.returncode, -signum)

    def test_interrupt_is_failed(self):
        timing = Timings()
        with redirect_stdout(io.StringIO()), self.assertRaises(KeyboardInterrupt):
            with timing.stage("interrupted"):
                raise KeyboardInterrupt()
        self.assertEqual(timing.records[0]["status"], "failed")


class FocusedTests(unittest.TestCase):
    def run_suite(self, argv):
        with patch.object(validate.TIMINGS, "run") as run, redirect_stdout(io.StringIO()):
            validate.main(argv)
        return run

    def test_each_rust_crate_can_run_without_aeneas(self):
        for crate, manifest in validate.CRATES.items():
            with self.subTest(crate=crate):
                run = self.run_suite(["rust", "--crate", crate])
                self.assertEqual(run.call_count, 1)
                self.assertIn(manifest, run.call_args.args[0])
                self.assertIn("--locked", run.call_args.args[0])

    def test_default_rust_runs_all_four_crates(self):
        self.assertEqual(self.run_suite(["rust"]).call_count, 4)

    def test_models_compile_in_dependency_order_and_fresh_directory(self):
        run = self.run_suite(["lean-models"])
        calls = run.call_args_list
        self.assertEqual([Path(c.args[0][-1]).stem for c in calls], list(validate.MODELS))
        self.assertTrue(all("-DwarningAsError=true" in c.args[0] for c in calls))
        self.assertEqual(len({c.kwargs["env"]["LEAN_PATH"] for c in calls}), 1)
        self.assertIn("CoreScalarJs", validate.MODELS)
        self.assertEqual(validate.MODELS[:3], ("CoreScalar", "CoreUnsignedValues", "LlbcUnsigned"))
        self.assertEqual(validate.MODELS[:2], ("CoreScalar", "CoreUnsignedValues"))
        self.assertIn("CoreArrays", validate.MODELS)
        self.assertIn("CoreRecordStorage", validate.MODELS)
        self.assertLess(validate.MODELS.index("CoreRecordStorage"), validate.MODELS.index("CoreStorageEffects"))
        self.assertLess(validate.MODELS.index("CoreAddJs"), validate.MODELS.index("CoreScalarJs"))
        self.assertFalse(Path(calls[0].kwargs["env"]["LEAN_PATH"]).exists())

    def test_invalid_combinations_fail_before_work(self):
        for argv in (["records"], ["lean-models", "--crate", "core"], ["unknown"]):
            with self.subTest(argv=argv), patch.object(validate, "execute") as execute:
                with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
                    validate.main(argv)
                self.assertEqual(error.exception.code, 2)
                execute.assert_not_called()

    def test_integration_always_builds_first(self):
        for suite in ("scanner", "branching", "records", "calls"):
            events = []
            with self.subTest(suite=suite), patch.object(validate.TIMINGS, "run", side_effect=lambda *a, **k: events.append("build")):
                with patch.object(verify, "stage_scalar_runtimes", side_effect=lambda *a: events.append("stage")), \
                        patch.object(verify, f"verify_{suite}", side_effect=lambda *a: events.append("suite")):
                    with redirect_stdout(io.StringIO()):
                        validate.main([suite, "--aeneas-dir", "/test/bundle"])
            self.assertEqual(events, ["build", "stage", "suite"])

    def test_focused_syntax_suites_can_import_fresh_scalar_runtime(self):
        for suite in ("const_items", "ranges", "iterators", "closures", "collections", "unwrap"):
            with self.subTest(suite=suite), tempfile.TemporaryDirectory() as folder:
                root = Path(folder)
                (root / "rust-toolchain.toml").write_text('channel = "test-nightly"\n')
                events = []

                def build(*args, **kwargs):
                    events.append("build")
                    dist = root / "dist"
                    dist.mkdir()
                    for name in ("scalar.mjs", "scalar-add.mjs"):
                        (dist / name).write_text(name)

                def run_suite(bundle, env, output):
                    events.append("suite")
                    for name in ("scalar.mjs", "scalar-add.mjs"):
                        self.assertEqual((output / name).read_text(), name)

                with patch.object(validate, "ROOT", root), patch.object(verify, "ROOT", root), \
                        patch.object(validate.TIMINGS, "run", side_effect=build), \
                        patch.object(verify, f"verify_{suite}", side_effect=run_suite), \
                        redirect_stdout(io.StringIO()):
                    validate.main([suite, "--aeneas-dir", "/test/bundle"])
                self.assertEqual(events, ["build", "suite"])

    def test_build_failure_prevents_suite_and_writes_failed_report(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            failure = subprocess.CalledProcessError(9, "build")
            with patch.object(validate.TIMINGS, "run", side_effect=failure), patch.object(verify, "verify_records") as records:
                with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError):
                    validate.main(["records", "--aeneas-dir", "/test/bundle", "--timings-json", str(report)])
            records.assert_not_called()
            self.assertEqual(json.loads(report.read_text())["records"][-1]["status"], "failed")

    def test_revised_application_compares_original_document_and_both_builds(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            llbc, scoped, full = (root / name for name in ("llbc", "scoped", "full"))
            for fixture in (llbc, scoped, full):
                fixture.mkdir()
            files = {"todo-dom.mjs": "js", "todo-dom.d.mts": "ts"}
            build = {"files": {"dist/" + k: v for k, v in files.items()},
                     "source": "original", "bindings": "bindings"}
            (llbc / "build.json").write_text(json.dumps(build))
            (scoped / "receipt.json").write_text(json.dumps({"hashes": files}))
            receipt = {"hashes": files, "original": "original", "bindings": "bindings",
                       "declarationSelection": {"omitted": [12]}}
            result = full / "receipt.json"
            result.write_text(json.dumps(receipt))
            verify.check_revised_full_input(llbc, scoped, full)
            for change in ({"original": "another"}, {"bindings": "other"},
                           {"declarationSelection": {"omitted": []}},
                           {"hashes": {**files, "todo-dom.mjs": "other"}},
                           {"hashes": {**files, "todo-dom.d.mts": "other"}}):
                result.write_text(json.dumps({**receipt, **change}))
                with self.assertRaisesRegex(SystemExit, "programs disagree"):
                    verify.check_revised_full_input(llbc, scoped, full)
            # Identical scoped and full outputs still have to match LLBC.
            for name in files:
                result.write_text(json.dumps(receipt))
                wrong = dict(build["files"])
                wrong["dist/" + name] = "other"
                (llbc / "build.json").write_text(json.dumps({**build, "files": wrong}))
                with self.assertRaisesRegex(SystemExit, "programs disagree"):
                    verify.check_revised_full_input(llbc, scoped, full)
            (llbc / "build.json").write_text(json.dumps(build))
            (scoped / "receipt.json").write_text(json.dumps({"hashes": {}}))
            with self.assertRaisesRegex(SystemExit, "programs disagree"):
                verify.check_revised_full_input(llbc, scoped, full)

    def test_full_gate_keeps_all_integration_checks(self):
        events = []
        helpers = ["verify_llbc_unsigned", "verify_llbc_u8_switches", "verify_generated_scalars", "verify_scalar_core", "verify_calls", "verify_branching", "verify_signed_float", "verify_bit_ops", "verify_wrapping_checked", "verify_compare_not", "verify_decimal_step", "verify_u8_ops", "verify_u64_ops", "verify_const_items", "verify_ranges", "verify_iterators", "verify_closures", "verify_format_macro", "verify_collections", "verify_text_maps", "verify_integer_to_string", "verify_vec_sort", "verify_unwrap", "verify_payload_enum", "verify_result_try", "verify_str_parse", "verify_generics", "verify_differential", "verify_scanner", "verify_compact_scanner",
                   "verify_typed_host", "verify_host_callbacks", "verify_numeric_enum", "verify_try_from_enum",
                   "verify_dom_rust_types", "verify_todo", "verify_records", "verify_quickstart", "verify_certify_crate", "verify_explicit_units", "verify_browser", "verify_shared_counter_browser",
                   "verify_dom_examples", "verify_shared_todo_browser",
                   "verify_revised_todo_browser", "benchmark_backends"]
        with ExitStack() as stack:
            root = Path(stack.enter_context(tempfile.TemporaryDirectory()))
            (root / "rust-toolchain.toml").write_bytes((verify.ROOT / "rust-toolchain.toml").read_bytes())
            stack.enter_context(patch.object(verify, "ROOT", root))
            stages = {
                name: stack.enter_context(patch.object(
                    verify, name, side_effect=lambda *a, name=name: events.append(name)))
                for name in helpers
            }
            full_check = stack.enter_context(patch.object(verify, "check_revised_full_input"))
            run = stack.enter_context(patch.object(verify.TIMINGS, "run"))
            stack.enter_context(patch.object(verify.shutil, "copyfile"))
            stack.enter_context(patch.object(verify, "emit_fixture", return_value=Path("fixture.mjs")))
            stack.enter_context(patch.object(verify, "extract_fixture", return_value=Path("fixture.llbc")))
            refusal = stack.enter_context(patch.object(verify, "verify_rejection"))
            with redirect_stdout(io.StringIO()):
                verify.verify_all(argparse.Namespace(aeneas_dir=Path("/bundle"), chrome="chrome", chrome_no_sandbox=False,
                                                      aeneas_todo=True))
            llbc_call, aeneas_call = stages["verify_shared_todo_browser"].call_args_list
            fixture = llbc_call.args[2]
            [build] = [call for call in run.call_args_list if call.args[0][:2] == ["bash", "tools/build.sh"]]
            build_env = build.kwargs["env"]
            self.assertEqual(build_env.get("JS_BACKEND"), os.environ.get("JS_BACKEND"))
            aeneas_browser = aeneas_call.args[2]
            self.assertEqual(aeneas_call.args[3], "aeneas")
            self.assertEqual(aeneas_browser.parent.parent, root / "target/browser-fixtures/todo-shared-aeneas")
            self.assertEqual(build_env["AENEAS_TODO_SHARED_BROWSER_OUTPUT"], str(aeneas_browser))
            self.assertEqual(build_env["AENEAS_TODO_PROOF_OUTPUT"], str(aeneas_browser.parent / "proof"))
            revised = stages["verify_revised_todo_browser"]
            revised_fixture = Path(build_env["LLBC_REVISED_BROWSER_OUTPUT"])
            revised_llbc, revised_functional, revised_full = revised.call_args_list
            self.assertEqual(revised_llbc.args, ("chrome", False, revised_fixture))
            revised_aeneas = Path(build_env["AENEAS_REVISED_BROWSER_OUTPUT"])
            self.assertEqual(revised_functional.args, ("chrome", False, revised_aeneas, "aeneas"))
            full = Path(build_env["AENEAS_REVISED_FULL_OUTPUT"])
            self.assertTrue(full.is_dir())
            self.assertEqual(full.parent, revised_aeneas.parent)
            self.assertNotEqual(full, revised_aeneas)
            full_check.assert_called_once_with(revised_fixture, revised_aeneas, full)
            self.assertEqual(revised_full.args, ("chrome", False, full, "aeneas"))
            self.assertTrue(revised_aeneas.is_dir())
            self.assertEqual(revised_aeneas.parent, aeneas_browser.parent.parent)
            self.assertNotEqual(revised_aeneas, aeneas_browser.parent)
            self.assertTrue(revised_fixture.is_dir())
            self.assertEqual(revised_fixture.parent, fixture.parent)
            self.assertNotEqual(revised_fixture, fixture)
            self.assertTrue(fixture.is_dir())
            self.assertEqual(fixture.parent, root / "target/browser-fixtures/todo-shared-llbc")
            self.assertEqual(build_env["LLBC_TODO_SHARED_BROWSER_OUTPUT"], str(fixture))
        self.assertEqual(events, helpers + ["verify_shared_todo_browser", "verify_revised_todo_browser",
                                           "verify_revised_todo_browser"])
        commands = [call.args[0] for call in run.call_args_list]
        self.assertEqual([c[4] for c in commands[:4]], list(validate.CRATES.values()))
        self.assertEqual(commands[6][:2], ["bash", "tools/build.sh"])
        self.assertEqual([c[-1] for c in commands if c[:2] == ["cargo", "test"] and "--features" in c
                          and "crates/backend-js/Cargo.toml" in c], ["compact-dispatch", "compact-control"])
        [audit] = [c for c in commands if c[:2] == ["node", "tools/verify_retirement.mjs"]]
        self.assertEqual(str(audit[3]), build_env["LLBC_RETIREMENT_INPUTS"])
        compact = stages["verify_compact_scanner"]
        compact.assert_called_once()
        self.assertEqual(compact.call_args.args[:6], (Path("/bundle"), audit[2] / "scanner.llbc",
                         audit[3] / "compact", "chrome", False, verify.SCANNER_PUBLISHED))
        self.assertEqual(audit[3].parent, root / "target")
        profiles = stages["verify_explicit_units"]
        profiles.assert_called_once()
        self.assertEqual(profiles.call_args.args[:2], (audit[2], audit[3]))
        self.assertEqual(profiles.call_args.args[3], Path("/bundle"))
        self.assertEqual(stages["verify_browser"].call_args.args[3], audit[3])
        [cli] = [c for c in commands if c[:2] == ["bash", "tools/cli_parity/run.sh"]]
        self.assertEqual(cli[2:], [Path("/bundle"), root / "target/emitter", audit[3] / "cli"])
        [views] = [c for c in commands if c[:2] == ["node", "tools/verify_observable_views.mjs"]]
        self.assertEqual(views[2:], [audit[3] / "comparison", audit[3] / "observations.json"])
        self.assertLess(commands.index(audit), commands.index(views))
        self.assertLess(commands.index(views), commands.index(cli))
        [package] = [c for c in commands if c[:2] == ["bash", "tools/cli_equivalence/verify.sh"]]
        self.assertEqual(package[2:], [Path("/bundle"), root / "target/cli-package",
                                       audit[3] / "cli", audit[3] / "compact/replay"])
        self.assertLess(commands.index(cli), commands.index(package))
        [admission] = [c for c in commands if c[:2] == [
            "bash", "tools/cli_equivalence/aeneas_features/verify_admission.sh"]]
        self.assertEqual(admission[2:], [Path("/bundle"), audit[3] / "functional-stage",
                                         audit[3] / "cli/build", audit[3] / "cli",
                                         "chrome", audit[3] / "functional-cli"])
        self.assertLess(commands.index(package), commands.index(admission))
        stages["verify_shared_counter_browser"].assert_called_once_with("chrome", False, audit[3])
        stages["benchmark_backends"].assert_called_once_with("chrome", False, revised_fixture, audit[3])
        self.assertEqual(audit[4:], [root / "target/emitter/debug", root / "node_modules/typescript/bin/tsc"])
        for suffix in ("mjs", "d.mts"):
            compare = ["cmp", root / "dist" / f"counter-shared-llbc.{suffix}",
                       audit[3] / "comparison" / f"counter.whole.{suffix}"]
            self.assertLess(commands.index(audit), commands.index(compare))
        self.assertEqual([c.args[0] for c in refusal.call_args_list], ["unsupported", "closure_callback", "unsupported_match", "owned_drop", "result_unwrap"])
        for script in ("tools/scalars.mjs", "tools/dom_boundary.mjs", "tools/todo_size.py", "tools/compare.mjs", "tools/checked_add.mjs"):
            self.assertTrue(any(script in c for c in commands), script)
        self.assertEqual(sum("--example" in c for c in commands), 3)

    def test_changed_scanner_cannot_reach_the_explicit_unit_replay(self):
        with tempfile.TemporaryDirectory() as folder:
            base = Path(folder)
            comparison = base / "comparison"
            comparison.mkdir()
            (base / "scanner-unit-llbc.mjs").write_bytes(b"checked")
            (comparison / "scanner.whole.mjs").write_bytes(b"altered")
            with redirect_stdout(io.StringIO()), self.assertRaises(subprocess.CalledProcessError) as error:
                verify.verify_explicit_units(base, base, os.environ, Path("/bundle"))
            self.assertEqual(error.exception.returncode, 1)
            self.assertEqual(error.exception.cmd, ["cmp", base / "scanner-unit-llbc.mjs",
                                                   comparison / "scanner.whole.mjs"])

    def test_full_gate_failure_writes_timing_and_propagates(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            argv = ["verify.py", "--aeneas-dir", "/bundle", "--chrome", "chrome", "--timings-json", str(report)]
            with patch.object(sys, "argv", argv), patch.object(verify, "verify_all", side_effect=RuntimeError("stop")):
                with redirect_stdout(io.StringIO()), self.assertRaisesRegex(RuntimeError, "stop"):
                    verify.main()
            self.assertEqual(json.loads(report.read_text())["records"][-1]["status"], "failed")


class BenchmarkSelectionTests(unittest.TestCase):
    def test_legacy_row_is_independent_of_installed_counter(self):
        for mode in ("default", "counter", "shared"):
            with self.subTest(mode=mode), tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                dist, inputs = root / "dist", root / "inputs"
                baseline = inputs / "benchmark-default"
                revised = root / "revised"
                for folder in (dist, baseline, revised / "dist"):
                    folder.mkdir(parents=True)
                (baseline / "selected-backend").write_text(mode)
                (inputs / "scanner-unit-llbc.mjs").write_text("shared scanner")
                (revised / "dist/todo-app.mjs").write_text("shared Todo")
                for name in ("todo-app", "counter", "scalar", "scalar-add", "scanner"):
                    for folder in (baseline, dist):
                        (folder / f"{name}.mjs").write_text(name)
                for suffix in ("mjs", "d.mts"):
                    (dist / f"counter-shared-llbc.{suffix}").write_text("shared " + suffix)
                if mode != "default":
                    (dist / "default").mkdir()
                    for name in ("counter.mjs", "scalar.mjs"):
                        (dist / "default" / name).write_bytes((dist / name).read_bytes())
                    for suffix in ("mjs", "d.mts"):
                        (dist / f"counter.{suffix}").write_text("shared " + suffix)
                if mode == "shared":
                    (dist / "todo-app.mjs").rename(dist / "default/todo-app.mjs")
                    (dist / "todo-app.mjs").write_text("shared Todo")
                with patch.object(verify, "ROOT", root), patch.object(subprocess, "run") as run, \
                        patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": ""}):
                    verify.benchmark_backends("chrome", False, revised, inputs)
                    bench = root / "target/bench"
                    for name in ("counter", "todo-app", "scanner"):
                        self.assertEqual((bench / "default" / f"{name}.mjs").read_text(), name)
                    self.assertEqual((bench / "shared/scanner.mjs").read_text(), "shared scanner")
                    self.assertEqual((bench / "shared/counter.mjs").read_text(), "shared mjs")
                    if mode != "default":
                        (dist / "counter.d.mts").write_text("legacy")
                        with self.assertRaisesRegex(SystemExit, "Installed counter"):
                            verify.benchmark_backends("chrome", False, revised, inputs)
                    (baseline / "counter.mjs").write_text("wrong")
                    with self.assertRaisesRegex(SystemExit, "Changed JS_BACKEND"):
                        verify.benchmark_backends("chrome", False, revised, inputs)
                    run.assert_called_once()


class SharedCounterTests(unittest.TestCase):
    def test_stage_checks_all_digests_and_isolates_browser_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "browser").mkdir()
            for page in ("test.html", "index.html", "main.mjs", "host.mjs"):
                (root / "browser" / page).write_text(page)
            (root / "node_modules/d3-format").mkdir(parents=True)
            source = root / "comparison"
            source.mkdir()
            (source / "counter.old.mjs").write_text("old")
            receipts, modules = {}, {}
            for name in ("counter", "host"):
                claims = {}
                for ext, key in (("mjs", "js"), ("d.mts", "declarations")):
                    label = f"{name}.{ext}"
                    data = label.encode()
                    (source / f"{name}.whole.{ext}").write_bytes(data)
                    claims[key] = hashlib.sha256(data).hexdigest()
                    modules[label] = data
                receipts[name] = {"whole": claims}
            (root / "report.json").write_text(json.dumps({"modules": receipts}))
            with patch.object(verify_shared_counter, "ROOT", root):
                site = root / "demo"
                site.mkdir()
                verify_shared_counter.stage(site, root)
                self.assertEqual({p.name: p.read_bytes() for p in (site / "dist").iterdir()}, modules)
                for i, path in enumerate(sorted(source.glob("*.whole.*"))):
                    data = path.read_bytes()
                    path.write_bytes(data + b" ")
                    attempt = root / f"stale-{i}"
                    attempt.mkdir()
                    with self.subTest(path=path.name), self.assertRaisesRegex(ValueError, "changed shared module"):
                        verify_shared_counter.stage(attempt, root)
                    path.write_bytes(data)


class DownloadTests(unittest.TestCase):
    def test_cold_warm_corrupt_and_bad_remote(self):
        # Exercise the actual setup function with a local curl stand-in, no network.
        script = (validate.ROOT / "tools/setup_ci.sh").read_text()
        function = script[script.index("download() {"):script.index("\ndownload \\")]
        with tempfile.TemporaryDirectory() as folder:
            folder = Path(folder)
            source, cached, log = folder / "source", folder / "cached", folder / "calls"
            source.write_bytes(b"pinned archive")
            digest = hashlib.sha256(source.read_bytes()).hexdigest()
            shell = '''set -euo pipefail
curl() { printf 'fetch\\n' >> "$CALLS"; cp "$SOURCE" "${@: -1}"; }
''' + function + '\ndownload unused "$DIGEST" "$CACHED"\n'
            if sys.platform == "darwin":
                # setup_ci is Linux-only; macOS's BSD checksum utility lacks --strict.
                shell = "sha256sum() { shasum -a 256 -c; }\n" + shell
            env = dict(os.environ, SOURCE=str(source), CACHED=str(cached), CALLS=str(log), DIGEST=digest)
            def run():
                return subprocess.run(["bash", "-c", shell], env=env, capture_output=True, text=True)
            self.assertEqual(run().returncode, 0)
            self.assertEqual(run().returncode, 0)
            self.assertEqual(log.read_text().splitlines(), ["fetch"])
            cached.write_bytes(b"corrupted cache")
            self.assertEqual(run().returncode, 0)
            self.assertEqual(cached.read_bytes(), source.read_bytes())
            self.assertEqual(len(log.read_text().splitlines()), 2)
            cached.unlink()
            source.write_bytes(b"wrong remote bytes")
            self.assertNotEqual(run().returncode, 0)
            self.assertFalse(cached.exists())


class UnsignedPublicationTests(unittest.TestCase):
    """Text fixtures exercise the caller protocol, not compiler/source behavior."""
    def check_publication(self, mode):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "tools").mkdir()
            script = root / "tools/verify_llbc_unsigned.mjs"
            script.write_text("// synthetic controller bytes\n")
            output = root / "target/llbc-unsigned-source"
            output.mkdir(parents=True)
            report = output / "report.json"
            report.write_text('{"old":true}')
            calls = []
            def mocked(command, **kwargs):
                calls.append(command)
                if "verify_llbc_unsigned.mjs" not in str(command[1]):
                    return
                if mode == "stale":
                    return  # A silent exit0 must not consume the old report.
                hashes = {}
                for name in ["host.mjs", "host.d.mts", "wasm32.mjs", "wasm32.d.mts"]:
                    data = ("synthetic " + name).encode()
                    (output / name).write_bytes(data)
                    hashes[name] = hashlib.sha256(data).hexdigest()
                data = {"complete": mode != "incomplete",
                        "harnessSourceSha256": hashlib.sha256(script.read_bytes()).hexdigest(),
                        "publishedFiles": hashes}
                if mode == "wrong-source":
                    data["harnessSourceSha256"] = "wrong"
                if mode == "wrong-output":
                    (output / "host.mjs").write_text("changed")
                report.write_text(json.dumps(data))
            with patch.object(verify, "ROOT", root), patch.object(verify.TIMINGS, "run", side_effect=mocked):
                verify.verify_llbc_unsigned(Path("/unused-bundle"), {})
            return calls

    def test_complete_fresh_report_binds_source_and_both_profile_outputs(self):
        self.assertEqual(len(self.check_publication("good")), 2)

    def test_silent_stale_incomplete_or_mismatched_reports_fail_before_ts(self):
        for mode in ["stale", "incomplete", "wrong-source", "wrong-output"]:
            with self.subTest(mode=mode), self.assertRaises(SystemExit):
                self.check_publication(mode)


class U8SwitchPublicationTests(unittest.TestCase):
    """Synthetic controller receipts only; no compiler/extraction is mocked as proof."""
    def check_stage(self, mode):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            tools = root / "tools"
            tools.mkdir()
            inputs = ("verify_llbc_u8_switches.mjs", "llbc_u8_switch_fixture.rs",
                      "llbc_u8_switch_bridge.rs", "llbc_u8_switch_native.rs",
                      "llbc_u8_switch_wasm.rs", "llbc_u8_switch_assertions.mjs",
                      "llbc_u8_switch_checks.mjs", "llbc_u8_switch_mutations.mjs",
                      "lean_rejection.mjs", "llbc_unsigned_outputs.mjs")
            inputs = tuple("tools/" + name for name in inputs) + ("dist/scalar.mjs",)
            for name in inputs:
                (root / name).parent.mkdir(parents=True, exist_ok=True)
                (root / name).write_text("synthetic input " + name)
            output = root / "target/llbc-u8-switch-source"
            output.mkdir(parents=True)
            report = output / "report.json"
            report.write_text('{"old":true}')
            def mocked(command, **kwargs):
                if mode == "silent":
                    return
                published = {}
                for name in ["host.mjs", "host.d.mts", "wasm32.mjs", "wasm32.d.mts"]:
                    data = ("synthetic fixture " + name).encode()
                    (output / name).write_bytes(data)
                    published[name] = hashlib.sha256(data).hexdigest()
                hashes = {name: hashlib.sha256((root / name).read_bytes()).hexdigest()
                          for name in inputs}
                if mode == "missing-input":
                    hashes.pop("tools/llbc_u8_switch_fixture.rs")
                report.write_text(json.dumps({"complete": mode != "incomplete",
                    "harnessSourceSha256": hashes["tools/verify_llbc_u8_switches.mjs"],
                    "sourceInputHashes": hashes, "publishedFiles": published}))
                if mode == "stale-input":
                    (tools / "llbc_u8_switch_fixture.rs").write_text("changed")
                if mode == "wrong-output":
                    (output / "host.mjs").write_text("changed")
            with patch.object(verify, "ROOT", root), patch.object(verify.TIMINGS, "run", side_effect=mocked) as run:
                verify.verify_llbc_u8_switches(Path("/unused-bundle"), {})
                return run.call_count

    def test_fresh_complete_u8_stage_binds_every_input_and_output(self):
        self.assertEqual(self.check_stage("good"), 1)

    def test_silent_incomplete_or_stale_u8_stage_never_reuses_fixtures(self):
        for mode in ["silent", "incomplete", "missing-input", "stale-input", "wrong-output"]:
            with self.subTest(mode=mode), self.assertRaises(SystemExit):
                self.check_stage(mode)


if __name__ == "__main__":
    unittest.main()


class ProofAreaTests(unittest.TestCase):
    """PRs and main pushes run proof areas only when safe."""

    def tracked(self):
        return subprocess.run(["git", "ls-files", "-z"], cwd=ci_areas.ROOT, check=True,
                              capture_output=True).stdout.decode().split("\0")

    def test_area_files_exist_and_lean_dependents_stay_inside(self):
        importers = ci_areas.lean_importers()
        for name, area in ci_areas.AREAS.items():
            # verify.yml runs tools/proof_areas/<area>.sh for each selected area.
            self.assertEqual(area["script"], f"tools/proof_areas/{name}.sh")
            self.assertTrue((ci_areas.ROOT / area["script"]).is_file(), name)
            for path in area["files"]:
                self.assertTrue((ci_areas.ROOT / path).is_file(), path)
                self.assertEqual(ci_areas.area_of(path, importers), name, path)

    def test_no_other_file_uses_an_area_file(self):
        # A consumer outside the area (say tools/build.sh running a proof) would make a
        # change to it reach checks the area does not run.
        tracked = [path for path in self.tracked() if path and not ci_areas.is_docs(path)]
        for name, area in ci_areas.AREAS.items():
            # The selector and its tests name area files as data.
            allowed = {*area["files"], area["script"], *area["comments"], "tools/ci_areas.py",
                       "tools/test_validation_tooling.py", "tools/test_ci_classify.sh"}
            for path in area["files"]:
                stem = Path(path).stem
                users = sorted(other for other in tracked if other not in allowed and
                               stem in (ci_areas.ROOT / other).read_text(encoding="utf-8", errors="ignore"))
                self.assertEqual(users, [], f"{path} ({name}) is used outside its area")

    def test_selection(self):
        self.assertEqual(ci_areas.select(["proof/BrowserRuntime.lean", "docs/emission-proof.md"]),
                         (False, ["browser-proofs"]))
        self.assertEqual(ci_areas.select(["README.md"]), (False, []))
        with redirect_stderr(io.StringIO()):
            self.assertEqual(ci_areas.select(["proof/BrowserRuntime.lean", "emitter/src/lib.rs"]), (True, []))
            # BrowserBoundary prints dom-checked.mjs, which the apps use: full gate.
            self.assertEqual(ci_areas.select(["proof/BrowserBoundary.lean"]), (True, []))
            self.assertEqual(ci_areas.select(["tools/ci_areas.py"]), (True, []))

    def test_main_push_plans_the_entire_forward_diff_from_the_checked_out_commit(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            def git(*args):
                return subprocess.run(["git", *args], cwd=root, check=True,
                                      capture_output=True, text=True).stdout.strip()

            def commit():
                git("add", "-A")
                git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                    "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
                return git("rev-parse", "HEAD")

            def route(base, head, event="push"):
                return ci_areas.workflow_plan(event, base, head, root)

            def set_file(path, text):
                file = root / path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_text(text)
                return file

            git("init", "-q")
            proof = "proof/BrowserRuntime.lean"
            owned = set_file(proof, "def x := 1\n")
            base = commit()
            owned.write_text("def x := 2\n")
            area_head = commit()
            with patch.object(ci_areas, "lean_importers", return_value={}) as imports:
                self.assertEqual(route(base, area_head), "browser-proofs")
                imports.assert_called_once_with(root)
                self.assertEqual(route(base, area_head, "pull_request"), "browser-proofs")
                self.assertEqual(route(base, area_head, "workflow_dispatch"), "full")
                for unknown in ("", "0" * 40, "1" * 40, area_head,
                                git("rev-parse", f"{base}^{{tree}}")):
                    self.assertEqual(route(unknown, area_head), "full")
                # A different known commit or a missing after SHA cannot put
                # this checked-out tree on the area route.
                self.assertEqual(route(base, "1" * 40), "full")
                self.assertEqual(route(base, base), "full")
                git("checkout", "-q", "--detach", base)
                self.assertEqual(route(base, area_head), "full")
                set_file("README.md", "Unrelated branch\n")
                divergent = commit()
                git("checkout", "-q", "--detach", area_head)
                self.assertEqual(route(divergent, area_head), "full")
                set_file("emitter/src/lib.rs", "fn changed() {}\n")
                commit()
                set_file("README.md", "Last commit is docs only\n")
                mixed = commit()
                self.assertEqual(route(base, mixed), "full")
                git("checkout", "-q", "--detach", area_head)
                git("mv", proof, "proof/BrowserRuntime.old.md")
                self.assertEqual(route(area_head, commit()), "full")
                git("checkout", "-q", "--detach", area_head)
                owned.unlink()
                self.assertEqual(route(area_head, commit()), "full")
                git("checkout", "-q", "--detach", area_head)
                set_file("tools/proof_areas/browser-proofs.sh", "exit 0\n")
                self.assertEqual(route(area_head, commit()), "full")
            git("checkout", "-q", "--detach", area_head)
            with patch.object(ci_areas, "lean_importers", side_effect=FileNotFoundError):
                self.assertEqual(route(base, area_head), "full")

    def test_main_only_todo_inputs_stay_on_the_full_route(self):
        # The two post-merge Aeneas TodoMVC replays use the generated browser
        # substrate (not the area's independent proofs) and archived revision.
        for path in ("proof/BrowserBoundary.lean", "proof/BrowserGuards.lean",
                     "proof/BrowserJson.lean", "tools/verify.py",
                     "tools/fixtures/original-todo-revision"):
            with self.subTest(path=path):
                self.assertEqual(ci_areas.select([path]), (True, []))

    def test_a_new_importer_outside_the_area_needs_the_full_gate(self):
        with tempfile.TemporaryDirectory() as folder, redirect_stderr(io.StringIO()):
            root = Path(folder)
            (root / "proof").mkdir()
            (root / "unlisted/nested").mkdir(parents=True)
            subprocess.run(["git", "init", "-q"], cwd=root, check=True)
            (root / "proof/Owned.lean").write_text("def x := 1\n")
            other = root / "unlisted/nested/Other.lean"
            other.write_text("def y := 2\n")
            subprocess.run(["git", "add", "."], cwd=root, check=True)
            areas = {"a": {"script": "a.sh", "files": ["proof/Owned.lean"], "comments": []}}
            paths = ["proof/Owned.lean"]
            self.assertEqual(ci_areas.select(paths, root, areas), (False, ["a"]))
            for header in ("  import Owned\n", "module\npublic import Owned\n",
                           "module\nmeta import Owned\n", "module\nimport all Owned\n",
                           "/- outer /- inner -/ -/\nimport Owned\n"):
                other.write_text(header + "def y := 2\n")
                self.assertEqual(ci_areas.select(paths, root, areas), (True, []), header)
            other.write_text("import\n")
            self.assertEqual(ci_areas.select(paths, root, areas), (True, []))
            with patch.object(ci_areas, "read_imports", side_effect=FileNotFoundError):
                self.assertEqual(ci_areas.select(paths, root, areas), (True, []))
            (root / paths[0]).unlink()
            self.assertEqual(ci_areas.select(paths, root, areas), (True, []))
