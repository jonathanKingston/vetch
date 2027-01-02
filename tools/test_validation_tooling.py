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
import threading
import unittest
from unittest.mock import patch

import certify_aeneas_units as units
import certify_crate
import ci_areas
import lean_models
import test_browser_guards_mutants as guards
import test_counter_validation as counter
import validate
import verify
import verify_dom_examples
import verify_shared_counter
import verify_compact_scanner
from validation_timing import Timings


from llbc_fixtures import function_slots as _function_slots


class CrateExportTests(unittest.TestCase):
    def setUp(self):
        functions = []
        for index, path in enumerate([["first"], ["other"], ["inner", "nested"], ["nested"]]):
            functions.append({
                "def_id": index, "src": "Normal",
                "item_meta": {
                    "name": [{"Ident": [part, 0]} for part in ["demo", *path]],
                    "is_local": True, "is_extern": False, "has_errors": False,
                    "attr_info": {"public": True, "exported": True, "rename": None},
                },
            })
        functions[-1]["item_meta"]["attr_info"].update(public=False, exported=False)
        self.llbc = {"has_errors": False, "translated": {"crate_name": "demo", "fun_decls": [*_function_slots(functions), {"Err": {"reason": "NotUsed"}}]}}

    def test_inventory_retains_implicit_exports_and_respects_filter_before_renaming(self):
        bindings = {"exports": {"first": "chosen"}}
        rows = [[0, "first", "chosen"], [1, "other", "other"]]
        self.assertEqual(certify_crate.emitted_exports(self.llbc, bindings, rows),
                         ([("first", "chosen"), ("other", "other")], {}))
        bindings["export_only"] = ["other"]
        self.assertEqual(certify_crate.emitted_exports(self.llbc, bindings, rows[1:]),
                         ([("other", "other")], {}))
        with self.assertRaisesRegex(SystemExit, "export_only"):
            certify_crate.emitted_exports(self.llbc, bindings, rows)

    def test_inventory_requires_actual_distinct_emitted_functions(self):
        row = [0, "first", "first"]
        for bindings, rows in [
            ({}, []), ({}, [row, row]), ({}, [[1, "first", "first"]]),
            ({}, [[0, "first"]]), ({}, [[0, "first", None]]),
            ({}, [[3, "nested", "nested"]]), ({}, [[4, "missing", "missing"]]),
            ({"exports": {"absent": "newName"}}, [row]),
            ({"exports": {"first": "renamed"}}, [row]),
            ({"export_only": ["first", "absent"]}, [row]),
        ]:
            with self.subTest(bindings=bindings, rows=rows), self.assertRaises(SystemExit):
                certify_crate.emitted_exports(self.llbc, bindings, rows)

    def test_nested_name_is_never_certified_as_a_different_top_level_function(self):
        with tempfile.TemporaryDirectory() as folder, patch("lean_checker.build_checker") as build, \
                patch.object(certify_crate, "certify") as check, redirect_stderr(io.StringIO()), \
                redirect_stdout(io.StringIO()):
            root = Path(folder)
            model, bindings, module, inventory = (root / name for name in
                                                  ["lib.llbc", "bindings.json", "out.mjs", "exports.json"])
            model.write_text(json.dumps(self.llbc))
            bindings.write_text('{"export_only":["nested"]}')
            inventory.write_text('[[2,"nested","nested"]]')
            original = "export function nested(x) { return x; }\n"
            module.write_text(original)
            for flags, code in [([], 0), (["--require"], 1)]:
                with patch.object(sys, "argv", ["certify_crate.py", *flags, root, root, model,
                                               bindings, module, inventory]):
                    self.assertEqual(certify_crate.main(), code)
                report = json.loads((root / "out.certified/report.json").read_text())
                self.assertEqual(report["certified"], [])
                self.assertEqual([r["export"] for r in report["unverified"]], ["nested"])
                self.assertEqual(module.read_text(), original)
            build.assert_not_called()
            check.assert_not_called()
            stage = root / "build"
            stage.mkdir()
            with patch.object(sys, "argv", ["certify_crate.py", "--retire", module, stage]):
                self.assertEqual(certify_crate.main(), 0)
                self.assertEqual(certify_crate.main(), 0)  # No old output remains.
            self.assertFalse((root / "out.certified").exists())
            self.assertEqual(json.loads((stage / "retired.certified/report.json").read_text()), report)

    def test_certification_refuses_to_erase_unrelated_or_modified_outputs(self):
        for kind in ["file", "foreign", "link", "dangling", "bad_marker", "marker_link",
                     "wrong_module", "extra_file", "extra_dir", "modified", "nested_link"]:
            with self.subTest(kind=kind), tempfile.TemporaryDirectory() as folder:
                root = Path(folder)
                output = root / "api.mjs"
                output.write_text("export {};")
                stage, old = root / "stage", root / "api.certified"
                stage.mkdir()
                user = root / "notes"
                user.write_text("keep")
                if kind == "file":
                    old.write_text("keep")
                elif kind in ("link", "dangling"):
                    old.symlink_to(root / "missing" if kind == "dangling" else root)
                else:
                    (old / "work").mkdir(parents=True)
                    report = old / "report.json"
                    report.write_text("{}")
                    marker = old / certify_crate.MARKER
                    if kind == "marker_link":
                        marker.symlink_to(user)
                    elif kind != "foreign":
                        owner = root / "other.mjs" if kind == "wrong_module" else output
                        marker.write_bytes(certify_crate.tree_manifest(old, owner))
                    if kind == "bad_marker":
                        marker.write_text("{}")
                    elif kind == "extra_file":
                        (old / "work/notes").write_text("keep")
                    elif kind == "extra_dir":
                        (old / "work/empty").mkdir()
                    elif kind == "modified":
                        report.write_text("keep")
                    elif kind == "nested_link":
                        (old / "work/link").symlink_to(user)
                with self.assertRaisesRegex(SystemExit, "refusing to replace"):
                    certify_crate.retire(output, stage)
                with patch.object(sys, "argv", ["certify_crate.py", root, root, root, root, output, root]), \
                        self.assertRaisesRegex(SystemExit, "refusing to replace"):
                    certify_crate.main()
                self.assertTrue(os.path.lexists(old))
                self.assertEqual(user.read_text(), "keep")
                self.assertEqual(list(stage.iterdir()), [])

    def test_large_crate_keeps_export_results_in_order_across_bounded_batches(self):
        exports = [(f"f{i}", f"f{i}") for i in range(257)]
        batches = []

        def invoke(command, env):
            if Path(command[-1]).name == "ExportBatch.lean":
                manifest = command[-1].with_name("requests.json")
                report = command[-1].with_name("report.json")
                self.assertFalse(report.exists())
                rows = json.loads(manifest.read_text())
                batches.append(len(rows))
                report.write_text(json.dumps([{"exit_code": 1, "error": row[1]} for row in rows]))
                return subprocess.CompletedProcess(command, 0, "", "")

        with tempfile.TemporaryDirectory() as folder, patch.object(certify_crate, "run", invoke):
            root = Path(folder)
            results = certify_crate.certify(root, root, root / "input.llbc", exports, root, None, {})
            self.assertEqual({p.name for p in root.iterdir()},
                             {f"batch-{i}.{kind}.json" for i in (0, 256) for kind in ("requests", "report")})
            for start, size in [(0, 256), (256, 1)]:
                self.assertEqual(len(json.loads((root / f"batch-{start}.requests.json").read_text())), size)
                self.assertEqual(len(json.loads((root / f"batch-{start}.report.json").read_text())), size)
        self.assertEqual(batches, [256, 1])
        self.assertEqual(list(results), [rust for rust, _ in exports])
        for rust, (ok, reason) in results.items():
            self.assertFalse(ok)
            self.assertTrue(reason.endswith(f"CrateModel.{rust}"))

    def mock_lean(self, output, checked, fault=""):
        """Only Aeneas and Lean may run. Every exported function uses the same shipped module."""
        def invoke(command, env=None, check=True):
            self.assertIn(Path(command[0]).name, ["lean", "aeneas"])
            stdout, stderr, code = "", "", 0
            if Path(command[-1]).name == "ExportBatch.lean":
                manifest = command[-1].with_name("requests.json")
                report = command[-1].with_name("report.json")
                requests = json.loads(manifest.read_text())
                outcomes = []
                for _, root_name, unit, source, *_ in requests:
                    if fault == "partial_export" and root_name == "CrateModel.other":
                        outcomes.append({"exit_code": 1, "error": "unsupported conversion"})
                        continue
                    outcomes.append({"exit_code": 0, "error": ""})
                    for path in (Path(unit), Path(source)):
                        self.assertFalse(path.exists())
                    Path(source).write_text(root_name)
                    params = ["i32"] if fault in ("signed", "missing_generated_rejects") else ["u32"]
                    if fault == "wrong_source":
                        root_name = "CrateModel.other"
                    Path(unit).write_text(json.dumps({"functions": [
                        {"name": root_name, "parameters": params, "result": "u32"}]}))
                report.write_text(json.dumps(outcomes))
            elif "-o" in command:
                compiled = command[-2]
                if compiled.stem.startswith("Artifact"):
                    for claim in ["source_eq0", "json_matches"]:
                        if fault != "missing_" + claim:
                            stdout += f"'AeneasCallsArtifact.{claim}' depends on axioms: []\n"
                    if fault == "source_stderr":
                        stderr = "unexpected warning"
                    if fault == "source_sorry":
                        stdout += "sorryAx"
                if fault != "missing_olean" or not compiled.stem.startswith("Artifact"):
                    compiled.touch()
            elif "--run" in command:
                self.assertEqual(command[4], "--reflected-kernel")
                ns, certificate, module, source, unit, manifest = command[5:11]
                self.assertEqual(command[11:14], [output.name, output.name, output])
                self.assertEqual((certificate.parent / command[14]).resolve(), output.resolve())
                name = json.loads(manifest.read_text())["exports"][0]["name"]
                self.assertFalse(certificate.exists())
                self.assertEqual(module, source.stem)
                self.assertEqual(source.read_text(), f"CrateModel.{ns[1:]}")
                self.assertEqual(json.loads(unit.read_text())["functions"][0]["name"], source.read_text())
                path = "../other.mjs" if fault == "wrong_module" else command[14]
                artifact = "Artifactother" if fault == "wrong_import" else module
                text = "import JsCore.Reflect\nimport JsCoreParse\nimport AeneasJsCoreCheck\n"
                text += f"import {artifact}\n\nset_option maxRecDepth 100000\n\nnamespace {ns}\nopen JsCore\n\n-- Source.\n"
                text += 'def javascript0 : String := ""\n\ndef characters0 : List Char := []\n\n'
                text += "theorem characters_match0 : String.ofList characters0 = javascript0 := by rfl\n\n"
                text += "-- Independently read the browser artifact during elaboration.\n"
                text += f"theorem bytes_match0 : javascript0 = include_str {json.dumps(path)} := by rfl\n\n"
                spec = json.dumps(output.name)
                text += f"def modules : List (String × List Char) := [({spec}, characters0)]\n\n"
                text += "/-- The program the shared JsCore parser reads from those bytes. -/\n"
                text += f"def program : Program := [({spec}, jsCoreModule! javascript0)]\n\n"
                text += "theorem parses : parseProgramChars modules = some program :=\n  by check_js_parse\n"
                text += f"#print axioms {ns}.parses\n"
                if fault == "wrong_program":
                    text = text.replace("jsCoreModule! javascript0", "jsCoreModule! other")
                if fault == "wrong_parse":
                    text = text.replace("parseProgramChars modules", "parseProgramChars other")
                text += f"theorem e0_{name}_agrees : True := by trivial\n"
                if fault not in ("signed", "missing_rejects"):
                    text += f"theorem e0_{name}_rejects : True := by trivial\n"
                if fault != "missing_certificate":
                    certificate.write_text("" if fault == "empty_certificate" else text)
                stdout = f"Aeneas exports certified: 1 ({name}); not certified: 0.\n"
                if fault == "driver_extra":
                    stdout += "unrelated output\n"
                if fault == "driver_stderr":
                    stderr = "unexpected warning"
                if fault == "driver_failed":
                    code = 1
                if fault == "unsupported":
                    stdout = f"Aeneas exports certified: 0 (); not certified: 1.\n  not certified: {name}: unsupported tree\n"
            elif command[0] == "lean" and "-o" not in command:
                certificate = command[-1]
                checked.append(certificate.stem)
                for claim in re.findall(r"^theorem (\w+)", certificate.read_text(), re.M):
                    if claim == "parses":
                        if fault != "missing_parse":
                            axioms = "unknown" if fault == "bad_parse_axiom" else "propext, Classical.choice, Quot.sound"
                            stdout += f"'{certificate.stem}.parses' depends on axioms: [{axioms}]\n"
                        continue
                    if fault == "missing_agrees" and claim.endswith("_agrees"):
                        continue
                    if fault == "missing_generated_rejects" and claim.endswith("_rejects"):
                        continue
                    if fault == "wrong_alias":
                        claim = claim.replace("chosen", "first")
                    stdout += f"'{certificate.stem}.{claim}' depends on axioms: [propext]\n"
                if fault == "kernel_silent":
                    stdout = ""
                if fault == "kernel_sorry":
                    stdout += "sorryAx"
                if fault == "kernel_stderr":
                    stderr = "unexpected warning"
                if fault == "kernel_failed":
                    code = 1
                if fault == "changed_bytes":
                    output.write_bytes(b"changed")
            return subprocess.CompletedProcess(command, code, stdout, stderr)
        return invoke

    def test_export_files_cannot_collide_with_batch_metadata_or_other_certificates(self):
        exports = [(s, s) for s in ("requests", "exported", "fooArtifact", "Gfoo")]
        checked = []
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            output = root / "module.mjs"
            output.write_text("shared")
            with patch.object(certify_crate, "run", self.mock_lean(output, checked)):
                results = certify_crate.certify(root, root, root / "input.llbc", exports, root, output, {})
        self.assertEqual(checked, ["G" + rust for rust, _ in exports])
        self.assertTrue(all(ok for ok, _ in results.values()))

    def test_shared_module_needs_source_and_alias_bound_kernel_evidence(self):
        for fault in ["", "signed", "source_stderr", "source_sorry", "missing_olean", "missing_source_eq0",
                      "missing_json_matches", "missing_certificate", "empty_certificate", "driver_stderr",
                      "driver_extra", "driver_failed", "missing_agrees", "missing_rejects", "missing_generated_rejects",
                      "wrong_alias", "kernel_silent", "kernel_sorry", "kernel_stderr", "kernel_failed", "unsupported",
                      "wrong_program", "wrong_parse", "missing_parse", "bad_parse_axiom",
                      "changed_bytes", "wrong_module", "wrong_source", "wrong_import"]:
            with self.subTest(fault=fault), tempfile.TemporaryDirectory() as folder, \
                    patch("lean_checker.build_checker") as build, patch.dict(os.environ, LEAN_PATH=""), \
                    redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
                root = Path(folder)
                build.return_value.__enter__.return_value = root
                module = root / "api module.mjs"
                model, bindings, inventory = (root / p for p in ["api.llbc", "bindings.json", "inventory.json"])
                original = b"export function chosen(x) { return x; }\r\n"
                module.write_bytes(original)
                model.write_text(json.dumps(self.llbc))
                bindings.write_text('{"exports":{"first":"chosen"}}')
                inventory.write_text('[[0,"first","chosen"]]')
                argv = ["certify_crate.py", "--require", root, root, model, bindings, module, inventory]
                report_path = module.with_suffix(".certified") / "report.json"
                success = fault in ("", "signed")
                with patch.object(sys, "argv", argv), patch.object(certify_crate, "run", self.mock_lean(module, [], fault)):
                    if fault in ("changed_bytes", "wrong_source"):
                        message = "changed during certification" if fault == "changed_bytes" else "exported tree"
                        with self.assertRaisesRegex(SystemExit, message):
                            certify_crate.main()
                        self.assertFalse(report_path.exists())
                        continue
                    self.assertEqual(certify_crate.main(), 0 if success else 1)
                self.assertEqual(module.read_bytes(), original)
                self.assertEqual(list(root.rglob("*.mjs")), [module])
                report = json.loads(report_path.read_text())
                self.assertEqual(report["module_sha256"], hashlib.sha256(original).hexdigest())
                self.assertEqual(report["llbc_sha256"], hashlib.sha256(model.read_bytes()).hexdigest())
                rows = report["certified" if success else "unverified"]
                self.assertEqual([(e["rust"], e["export"]) for e in rows], [("first", "chosen")])
                if success:
                    self.assertEqual(rows[0]["certificate"], "work/Gfirst.lean")
                if fault == "unsupported":
                    self.assertIn("chosen: unsupported tree", rows[0]["reason"])

    def test_partial_batch_keeps_individual_diagnostics_and_public_marker(self):
        for require in (False, True):
            with self.subTest(require=require), tempfile.TemporaryDirectory(prefix='export " Ω ') as folder, \
                    redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
                root = Path(folder)
                module = root / "api module.mjs"
                model, bindings, inventory = (root / p for p in ["api.llbc", "bindings.json", "inventory.json"])
                module.write_text("shared")
                model.write_text(json.dumps(self.llbc))
                bindings.write_text('{}')
                inventory.write_text('[[1,"other","other"],[0,"first","first"]]')
                checked = []
                with patch.object(certify_crate, "run", self.mock_lean(module, checked, "partial_export")):
                    code = certify_crate.certify_output(root, root, model, bindings, module, inventory,
                                                        require, checker={"LEAN_PATH": "cached"})
                self.assertEqual(code, int(require))
                self.assertEqual(checked, ["Gfirst"])
                published = module.with_suffix(".certified")
                work = published / "work"
                report = json.loads((published / "report.json").read_bytes())
                self.assertEqual([row["rust"] for row in report["certified"]], ["first"])
                self.assertEqual([row["rust"] for row in report["unverified"]], ["other"])
                self.assertIn("unsupported conversion", report["unverified"][0]["reason"])
                self.assertFalse((work / "other.json").exists())
                self.assertFalse((work / "Artifactother.lean").exists())
                self.assertEqual([row[1] for row in json.loads((work / "batch-0.requests.json").read_bytes())],
                                 ["CrateModel.other", "CrateModel.first"])
                self.assertEqual([r["exit_code"] for r in json.loads((work / "batch-0.report.json").read_bytes())],
                                 [1, 0])
                self.assertFalse({"ExportBatch.lean", "requests.json", "report.json"} & {p.name for p in work.iterdir()})
                self.assertEqual((published / certify_crate.MARKER).read_bytes(),
                                 certify_crate.tree_manifest(published, module))

    def test_public_export_batch_rejects_wrong_model_and_output_collisions(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(certify_crate, "run") as launch:
            root = Path(folder)
            request = ["CrateModel", "CrateModel.f", root / "f.json", root / "Artifactf.lean", "f.json"]
            for bad in [["Elsewhere", *request[1:]], [*request[:2], root / "batch-0.report.json", *request[3:]]]:
                with self.assertRaisesRegex(SystemExit, "CrateModel|duplicate"):
                    certify_crate.export_batches(root, root, [bad], {})
            (root / "batch-0.requests.json").write_text("old")
            with self.assertRaisesRegex(SystemExit, "already exists"):
                certify_crate.export_batches(root, root, [request], {})
            self.assertEqual((root / "batch-0.requests.json").read_text(), "old")
            launch.assert_not_called()

    def test_malformed_exporter_reports_abort_certification(self):
        success = {"exit_code": 0, "error": ""}
        for report in [None, [], [success, success], [None], [dict(success, extra=1)],
                       [dict(success, exit_code=False)], [dict(success, exit_code=2)],
                       [dict(success, error="refused")], [dict(success, error=None)]]:
            with self.subTest(report=report), tempfile.TemporaryDirectory() as folder:
                root = Path(folder)

                def invoke(command, env):
                    command[-1].with_name("report.json").write_text(json.dumps(report))
                    return subprocess.CompletedProcess(command, 0, "", "")

                with patch.object(certify_crate, "run", invoke), self.assertRaisesRegex(SystemExit, "exporter report"):
                    request = ["CrateModel", "CrateModel.f", root / "f.json", root / "Artifactf.lean", "f.json"]
                    certify_crate.export_batches(root, root, [request], {})


class AeneasUnitTests(unittest.TestCase):
    def test_default_edits_follow_the_reachable_shared_helpers(self):
        source = ("const $v1 = $s4_checkedAddU32($v2, $v3); if ($v3) { const $v4 = 7; }")
        for fn in ("sides_total", "mixed", "pick_u32"):
            edits = dict(units.default_edits("DefaultGenerics", fn, source))
            expected = {"checked add dropped", "condition negated"}
            if fn == "sides_total":
                expected.add("literal changed")
            self.assertEqual(set(edits), expected)
            self.assertEqual(edits["checked add dropped"], source.replace("$s4_checkedAddU32($v2, $v3)", "$v2"))
            self.assertEqual(len(set(edits.values())), len(edits))
            self.assertNotIn(source, edits.values())

    def test_default_result_edits_require_a_unique_return_and_preserve_guards_and_helpers(self):
        prefix = ('if (typeof $value !== "boolean") throw new Error();\n'
                  'const $v2 = $v1[1];\nconst $v3 = $v1[0];\n')
        for group, fn, label, before, after in [
            ("Branching", "equal_u32", "equality flipped", "$v3 === $v4", "$v3 !== $v4"),
            ("Branching", "different_u32", "equality flipped", "$v3 !== $v4", "$v3 === $v4"),
            ("Branching", "equal_bool", "equality flipped", "$v31 === $v4", "$v31 !== $v4"),
            ("Branching", "different_bool", "equality flipped", "$v3 !== $v41", "$v3 === $v41"),
            ("CompareNot", "ge_u32", "comparison made strict", "$v3 >= $v4", "$v3 > $v4"),
            ("CompareNotUsize", "ge_usize", "comparison made strict", "$v3 >= $v5", "$v3 > $v5"),
            ("CompareNotUsize", "gt_usize", "comparison made inclusive", "$v3 > $v5", "$v3 >= $v5"),
            ("DefaultGenerics", "swapped_left", "pair field switched", "$v3[0]", "$v3[1]"),
            ("DefaultGenerics", "swapped_flag", "pair field switched", "$v3[1]", "$v3[0]"),
        ]:
            tail = ("const $copy = $v0;\nreturn $copy;" if group == "DefaultGenerics" else "return $v0;")
            text = prefix + f"const $v0 = {before};\n{tail}"
            expected = prefix + f"const $v0 = {after};\n{tail}"
            with self.subTest(fixture=group, export=fn):
                self.assertEqual(dict(units.default_edits(group, fn, text)), {label: expected})
                for invalid in (prefix, expected, text.replace("return ", "return $other; "), text + "\n" + text):
                    with self.assertRaisesRegex(AssertionError, label):
                        units.default_edits(group, fn, invalid)

    def test_doubled_changes_the_constant_without_altering_the_helper(self):
        helper = "function $mul($a, $b) { const $product = $a * $b; return $product; }\n"
        source = helper + "const $x = 10; const $y = 2; const $z = $mul($x, $y);"
        edits = dict(units.default_edits("ConstItems", "doubled", source))
        self.assertEqual(edits["DOUBLE changed"], source.replace(" = 2;", " = 3;"))
        self.assertEqual(edits["multiplication made addition"], source.replace(" * ", " + "))
        for invalid in (helper, source + source):
            with self.assertRaisesRegex(AssertionError, "DOUBLE changed"):
                units.default_edits("ConstItems", "doubled", invalid)

    def test_dynamic_byte_offset_and_guard_edits_are_independently_required(self):
        source = ('function $index($array, $index) {\n'
                  '  if ($index >= $array.length) { throw new Error("Rust panic"); }\n'
                  '  const $v = $array[$index]; return $v;\n}\n')
        edits = dict(units.default_edits("ByteIndex", "read_byte", source))
        for label, before, after in [
            ("byte offset ignored", "= $array[$index];", "= $array[0];"),
            ("bounds check weakened", "if ($index >= $array.length)", "if ($index > $array.length)"),
        ]:
            with self.subTest(label=label):
                self.assertEqual(edits[label], source.replace(before, after))
                for invalid in (source.replace(before, after), source + before):
                    with self.assertRaisesRegex(AssertionError, label):
                        units.default_edits("ByteIndex", "read_byte", invalid)

    def test_shared_u64_literal_shifts_require_the_count_guard_direction_and_modulus(self):
        guard = 'if (typeof $x !== "bigint" || $x < 0n || $x > 18446744073709551615n) { throw new RangeError(); }'
        check = 'if (64n <= $r) { throw new Error("Rust panic"); }'
        for fn, count, result in (("shl_literal_u64", 63, "($l << $r) % 18446744073709551616n"),
                                  ("shr_literal_u64", 32, "$l >> $r")):
            source = guard + check + f"const $v = {count}n; return {result};"
            with self.subTest(fn=fn):
                edits = dict(units.default_edits("U64Ops", fn, source))
                self.assertEqual(edits["u64 literal changed"], source.replace(f"= {count}n;", f"= {count + 1}n;"))
                self.assertEqual(edits["u64 shift count masked before guard"], source.replace("<= $r", "<= ($r % 64n)"))
                self.assertEqual("u64 shift modulus changed" in edits, fn.startswith("shl"))
                for missing in (guard, check, result, f"= {count}n;"):
                    with self.assertRaisesRegex(AssertionError, "missing mutation targets"):
                        units.default_edits("U64Ops", fn, source.replace(missing, ""))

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
        source = ("const $v4 = $v5 > $zero; if (!$v4) { const $v11 = $s4_checkedAddU32($v10, $one); "
                  "const $v12 = $s8_checkedSubU32($v6, $one); }")
        edits = dict(units.default_edits("DefaultLoops", "nested", source))
        for name, before, after in [
            ("loop bound", "$v5 > $zero", "$v5 > 1"),
            ("step changed", "$s8_checkedSubU32($v6, $one)", "$s8_checkedSubU32($v6, 2)"),
            ("checked add dropped", "$s4_checkedAddU32($v10, $one)", "$v10"),
            ("condition negated", "if (!$v4)", "if ($v4)"),
        ]:
            with self.subTest(name=name):
                self.assertEqual(edits[name], source.replace(before, after))
                with self.assertRaisesRegex(AssertionError, name):
                    units.default_edits("DefaultLoops", "nested", source.replace(before, ""))

    def test_u8_arithmetic_requires_both_steps_in_compositions(self):
        bound = "if ($value > 255) { throw new Error(); }"
        sub = "const $v4 = $v2 - $v1; if ($v4 < 0) { throw new Error(); }"
        for fn, text in [("add_u8", bound), ("sub_u8", sub), ("spread_u8", bound + sub)]:
            edits = dict(units.default_edits("U8Ops", fn, text))
            for name, before, after in [("u8 add bound widened", bound, bound.replace("255", "256")),
                                        ("u8 subtraction made addition", sub,
                                         sub.replace(" - ", " + ").replace("< 0", "> 0xffffffff"))]:
                if before in text:
                    with self.subTest(fn=fn, name=name):
                        self.assertEqual(edits[name], text.replace(before, after))
                        with self.assertRaisesRegex(AssertionError, name):
                            units.default_edits("U8Ops", fn, text.replace(before, ""))

    def test_iterator_mutations_change_operations_and_require_their_targets(self):
        rem = "function $s7_checkedRemU32($l, $r) { return $l % $r; }\n"
        div = "function $s8_checkedDivU32($l, $r) { return Math.floor($l / $r); }\n"
        body = ("function $s0_checkU32($n) {}\nconst $two = 2; if ($v2) { "
                "const $v3 = $s7_checkedRemU32($v4, $two); }")
        wrapper = "function $entry($x) { return $kernel($x); }\nexport { $entry as halves };"
        for fn, program in [("classify", rem + div + body), ("halves", rem + div + body + wrapper),
                            ("parity_code", rem + body)]:
            with self.subTest(fn=fn):
                edits = dict(units.default_edits("Iterators", fn, program))
                self.assertEqual(edits["remainder made division"], program.replace("$l % $r", "Math.floor($l / $r)"))
                if fn == "parity_code":
                    self.assertNotIn("division made remainder", edits)
                else:
                    self.assertEqual(edits["division made remainder"], program.replace("Math.floor($l / $r)", "$l % $r"))
                    with self.assertRaisesRegex(AssertionError, "division made remainder"):
                        units.default_edits("Iterators", fn, program.replace(div, ""))
                with self.assertRaisesRegex(AssertionError, "remainder made division"):
                    units.default_edits("Iterators", fn, program.replace(rem, ""))
                bad, label = units.malformed_default("Iterators", fn, program)
                self.assertEqual(label, "duplicate helper")
                self.assertEqual(bad.count("function $s7_checkedRemU32("), 2)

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
                    self.assertEqual(cmd[:5], ["lean", "-DwarningAsError=true", "--run",
                                               out / "proof/RunValidateAeneasJs.lean", "--direct-kernel"])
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
                        computes.replace('"difference"', '"other"'),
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

            # Lean treats U+2028 and lone CR within a comment as part of the line.
            original = cert.read_text()
            for separator in ("\u2028", "\r"):
                cert.write_text(f"-- JS separator{separator}in one line\n" + original)
                check(1, error.replace(":3:2:", ":4:2:"))
                with self.assertRaises(AssertionError):
                    check(1, error.replace(":3:2:", ":5:2:"))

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


class ReflectedCertificateTests(unittest.TestCase):
    def certificate(self, build):
        config = counter.BUILDS[build]
        ns, entry = config["namespace"], config["modules"][0][1]
        return ns, entry, (Path(__file__).resolve().parents[1] / f"proof/generated/{ns}.lean").read_text()

    def test_output_filenames_use_lean_string_literals(self):
        self.assertEqual(certify_crate.lean_string("part\rname.mjs"), r'"part\x0dname.mjs"')
        self.assertEqual(certify_crate.lean_string('part "quote" é.mjs'), r'"part \"quote\" é.mjs"')
        self.assertEqual(certify_crate.lean_string("a\\b\tc\nd.mjs"), r'"a\\b\tc\nd.mjs"')

    def test_public_artifacts_prove_the_parser_matches_the_quoted_program(self):
        for build in counter.BUILDS:
            with self.subTest(build=build):
                ns, entry, proof = self.certificate(build)
                self.assertTrue(certify_crate.reflected_binding(proof, ns, entry, f"../../dist/{entry}"))

    def test_a_commented_binding_cannot_hide_a_sibling_include(self):
        ns, entry, proof = self.certificate("scanner")
        include = f"../../dist/{entry}"
        line = f'theorem bytes_match0 : javascript0 = include_str "{include}" := by rfl'
        other = line.replace(include, "../sibling/" + entry)
        prefix, bindings = proof.split("theorem characters_match0", 1)
        bindings = "theorem characters_match0" + bindings
        for changed in (proof.replace(line, other + "\n/-\n" + line + "\n-/"),
                        prefix + "/-\n" + bindings + "\n-/\n" + bindings.replace(line, other),
                        proof.replace("import JsCore.Reflect", "import Other")):
            self.assertFalse(certify_crate.reflected_binding(changed, ns, entry, include))

    def test_refusal_requires_a_successful_parser_proof_and_the_right_kernel_failure(self):
        ns, entry, proof = self.certificate("scanner")

        def error(name):
            line = next(i for i, text in enumerate(proof.splitlines(), 1) if text.startswith(f"theorem {name} "))
            return f"{ns}.lean:{line}:0: error: (kernel) application type mismatch\n  decide (Computes program)\n"

        checked = f"'{ns}.parses' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        failed = error("scan_computes")

        def check(output, text=proof, label="index-guard"):
            return counter.check_refusal(subprocess.CompletedProcess([], 1, output, ""), text, ns, entry, label)

        self.assertEqual(check(failed + checked), "kernel")
        self.assertEqual(check(error("bytes_match0") + checked, label="stale-bytes"), "bytes")
        for output in (failed, failed + checked.replace("propext", "sorryAx"),
                       failed + checked + error("parses"), error("bytes_match0") + checked):
            with self.subTest(output=output), self.assertRaises(AssertionError):
                check(output)
        with self.assertRaises(AssertionError):
            check(failed + checked, proof.replace("jsCoreModule! javascript0", "jsCoreModule! other"))
        with self.assertRaises(AssertionError):
            check(failed + checked, label="stale-bytes")


class CounterSchedulingTests(unittest.TestCase):
    def test_serial_mutations_run_once_in_order_with_original_files(self):
        for build, count in (("core", 14), ("llbc", 17)):
            with self.subTest(build=build):
                self.check_serial_mutations(build, count)

    def check_serial_mutations(self, build, count):
        labels = [*counter.BUILDS[build]["changes"], "trailing", "duplicate", "stale-bytes"]
        self.assertEqual(len(labels), count)
        mutations = {name: object() for name in labels}
        seen = []

        def check(name, files):
            self.assertIs(files, mutations[name])
            seen.append(name)
            return "bytes" if name == "stale-bytes" else "parser" if name == "duplicate" else "kernel"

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
        self.assertEqual(outcomes["stale-bytes"], "bytes")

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
        # docs/todo-demo.md specifies one generated module. Keep test.html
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


class LeanStartupTests(unittest.TestCase):
    tools = Path(__file__).resolve().parent

    def startup(self, *, workers="2", shard="all", fail="", retire=True):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            app, stage = root / "app path", root / "proof stage"
            (app / "tools").mkdir(parents=True)
            stage.mkdir()
            for ext in ("mjs", "d.mts"):
                (stage / f"scanner-unit-llbc.{ext}").write_text(ext)
            env = dict(os.environ, VETCH_LEAN_BUILD_WORKERS=workers, VETCH_BUILD_SHARD=shard,
                       LLBC_RETIREMENT_INPUTS=str(root) if retire else "", FAIL=fail)
            # Replace the timing wrapper. Each first command requires the
            # other to have started when both branches should be running.
            fake = root / "python3"
            env["PATH"] = str(root) + os.pathsep + env["PATH"]
            fake.write_text(r"""#!/usr/bin/env bash
set -euo pipefail
[[ $1 == */tools/validation_timing.py && $2 == -- ]]
if [[ $3 == lean ]]; then file=${!#}; else file=$4; fi
name=${file##*/}
name=${name%.*}
echo "$name" >> calls
if [[ $name == historical_scanner ]]; then
    [[ $5 == "$PWD/tool bundle" ]]
    [[ $(< scanner-unit-llbc.d.mts) == d.mts && $(< scanner-unit-llbc.mjs) == mjs ]]
fi
if [[ $VETCH_LEAN_BUILD_WORKERS == 2 && $VETCH_BUILD_SHARD != certs ]]; then
    case $name in
        JsCore) other=test_shared_scanner ;;
        test_shared_scanner) other=JsCore ;;
        *) other= ;;
    esac
    if [[ -n $other ]]; then
        : > "$name"
        for i in {1..500}; do [[ -f $other ]] && break; sleep 0.01; done
        [[ -f $other ]]
    fi
fi
if [[ ,$FAIL, == *,"$name",* ]]; then
    echo "failed $name" >&2
    if [[ $3 == lean ]]; then exit 17; else exit 19; fi
fi
""")
            fake.chmod(0o700)
            result = subprocess.run(["bash", self.tools / "lean_startup.sh", stage, app, root / "tool bundle"],
                                    cwd=root, env=env, text=True, capture_output=True, timeout=20)
            return result, (root / "calls").read_text().splitlines()

    def test_both_branches_join_and_propagate_failures(self):
        for failure, status in [("test_shared_scanner", 19), ("historical_scanner", 19),
                                ("JsCore", 17), ("test_shared_scanner,JsCore", 19)]:
            with self.subTest(failure=failure):
                result, calls = self.startup(fail=failure)
                self.assertEqual(result.returncode, status, result.stderr)
                for name in failure.split(","):
                    self.assertIn("failed " + name, result.stderr)
                self.assertEqual("historical_scanner" in calls, "test_shared_scanner" not in failure)
                self.assertEqual("JsCoreDenseTests" in calls, "JsCore" not in failure)
                if "JsCore" in failure:
                    self.assertNotIn("JsCoreText", calls)

    def test_serial_parallel_and_certs_shards(self):
        result, serial = self.startup(workers="1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(serial[:3], ["test_shared_scanner", "historical_scanner", "JsCore"])
        self.assertEqual(serial[-1], "JsCoreDenseTests")
        for shard, expected in [("main", serial), ("certs", serial[2:])]:
            result, calls = self.startup(shard=shard)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertCountEqual(calls, expected)
        result, calls = self.startup(retire=False)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertCountEqual(calls, [serial[0], *serial[2:]])

    def test_build_worker_setting(self):
        for workers in ("1", "2"):
            with patch.dict(os.environ, VETCH_LEAN_BUILD_WORKERS=workers), \
                    patch.object(lean_models, "schedule") as schedule:
                lean_models.build("core", Path("."))
                self.assertEqual(schedule.call_args.args[1], int(workers))
        for invalid in ("", "0", "3", "01", "bad"):
            result = subprocess.run(["bash", self.tools / "build.sh"], capture_output=True, text=True,
                                    env=dict(os.environ, VETCH_LEAN_BUILD_WORKERS=invalid), timeout=5)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, "")
            self.assertEqual(result.stderr, "VETCH_LEAN_BUILD_WORKERS must be 1 or 2\n")


class FocusedTests(unittest.TestCase):
    def test_handwritten_cases_cannot_drop_an_export_or_move_its_calls(self):
        names = ("show", "capture")
        calls = [{"fn": name} for name in names for _ in range(2)]

        def check(exports, cases):
            verify.check_differential_calls({"exports": dict.fromkeys(exports), "cases": cases},
                                            "example.rs", names, 2)

        check(names, calls)
        for exports, cases in [(names[:1], calls[:2]), (names[:1], calls),
                               (names, calls[:-1]), (names, calls[:2] * 2),
                               ((*names, "phantom"), calls)]:
            with self.subTest(exports=exports, cases=cases):
                with self.assertRaisesRegex(ValueError, "incomplete differential calls"):
                    check(exports, cases)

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

    def test_repeated_rust_selections_are_ordered_and_unique(self):
        run = self.run_suite(["rust", "--crate", "core", "--crate", "js", "--crate", "core"])
        commands = [c.args[0] for c in run.call_args_list]
        self.assertEqual([cmd[cmd.index("--manifest-path") + 1] for cmd in commands],
                         ["crates/core-ir/Cargo.toml", "crates/backend-js/Cargo.toml"])
        self.assertTrue(all("--locked" in c.args[0] and c.kwargs["check"] for c in run.call_args_list))

    def test_integration_batch_uses_one_fresh_build_and_separate_directories(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            (root / "dist").mkdir()
            events, directories = [], []
            pinned = {"RUSTUP_TOOLCHAIN": "test-nightly"}

            def build(command, **kwargs):
                self.assertEqual(command, ["bash", "tools/build.sh", Path("/test/bundle")])
                self.assertTrue(kwargs["check"])
                events.append("build")
                for name in ("scalar.mjs", "scalar-add.mjs"):
                    (root / "dist" / name).write_text(str(events.count("build")))

            def records(bundle, env, temp):
                self.assertEqual(env["RUSTUP_TOOLCHAIN"], "test-nightly")
                self.assertEqual((temp / "scalar.mjs").read_text(), str(events.count("build")))
                env["RECORDS_ONLY"] = "1"
                (temp / "private").touch()
                directories.append(temp)
                events.append("records")

            def calls(checkout, bundle, env, temp):
                self.assertEqual(checkout, root)
                self.assertEqual(bundle, Path("/test/bundle"))
                self.assertEqual((temp / "scalar-add.mjs").read_text(), str(events.count("build")))
                self.assertFalse((temp / "private").exists())
                self.assertNotIn("RECORDS_ONLY", env)
                directories.append(temp)
                events.append("calls")

            with patch.object(validate, "ROOT", root), patch.object(verify, "ROOT", root), \
                    patch.object(validate, "extraction_env", return_value=pinned) as pins, \
                    patch.object(validate.TIMINGS, "run", side_effect=build), \
                    patch.object(verify, "verify_records", side_effect=records), \
                    patch.object(verify, "verify_calls", side_effect=calls), redirect_stdout(io.StringIO()):
                for _ in range(2):
                    validate.main(["records", "--aeneas-dir", "/test/bundle", "--with-suite", "calls",
                                   "--with-suite", "records", "--with-suite", "calls"])
            self.assertEqual(pins.call_count, 2)
            self.assertEqual(events, ["build", "records", "calls"] * 2)
            self.assertEqual(len(set(directories)), 4)
            self.assertTrue(all(not temp.exists() for temp in directories))

    def test_mismatched_extractor_stops_before_build(self):
        with patch.object(validate, "extraction_env", side_effect=SystemExit("wrong bundle")) as pins, \
                patch.object(validate.TIMINGS, "run") as build, redirect_stdout(io.StringIO()):
            with self.assertRaisesRegex(SystemExit, "wrong bundle"):
                validate.main(["records", "--with-suite", "calls", "--aeneas-dir", "/test/bundle"])
            pins.assert_called_once_with(Path("/test/bundle").resolve(), aeneas=True)
            build.assert_not_called()

    def test_certificate_shard_cannot_supply_an_integration_build(self):
        with patch.dict(os.environ, VETCH_BUILD_SHARD="certs"), redirect_stdout(io.StringIO()), \
                patch.object(validate.TIMINGS, "run") as build, patch.object(verify, "stage_scalar_runtimes") as stage, \
                patch.object(verify, "verify_records"), patch.object(verify, "verify_calls"):
            for extra in ([], ["--with-suite", "calls"]):
                with self.subTest(extra=extra), self.assertRaisesRegex(SystemExit, "VETCH_BUILD_SHARD=certs"):
                    validate.main(["records", "--aeneas-dir", "/test/bundle", *extra])
            build.assert_not_called()
            stage.assert_not_called()
            validate.main(["build", "--aeneas-dir", "/test/bundle"])
            build.assert_called_once()

    def test_integration_batch_stops_and_records_a_suite_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "timings.json"
            with patch.object(validate, "extraction_env", return_value={}), \
                    patch.object(validate.TIMINGS, "run") as build, patch.object(verify, "stage_scalar_runtimes"), \
                    patch.object(verify, "verify_records", side_effect=SystemExit("mismatch")), \
                    patch.object(verify, "verify_calls") as calls, redirect_stdout(io.StringIO()):
                with self.assertRaisesRegex(SystemExit, "mismatch"):
                    validate.main(["records", "--aeneas-dir", "/test/bundle", "--with-suite", "calls",
                                   "--timings-json", str(report)])
                build.assert_called_once()
                calls.assert_not_called()
            record = json.loads(report.read_text())["records"][-1]
            self.assertEqual(record["status"], "failed")
            self.assertIn("records calls", record["name"])

    def test_build_sharing_excludes_other_routes(self):
        for suite in ("rust", "lean-models", "build", "async", "syntax", "certificate-preflight", "certificates"):
            for first, other in [(suite, "calls"), ("records", suite)]:
                with self.subTest(first=first, other=other), patch.object(validate, "execute") as execute, \
                        redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as failure:
                    validate.main([first, "--aeneas-dir", "/test/bundle", "--with-suite", other])
                self.assertEqual(failure.exception.code, 2)
                execute.assert_not_called()

    def test_default_rust_runs_all_four_crates(self):
        self.assertEqual(self.run_suite(["rust"]).call_count, 4)

    def test_focused_async_rebuilds_and_checks_runtime_only(self):
        with patch.object(validate.verify_async, "check") as check:
            self.run_suite(["async", "--aeneas-dir", "/bundle"]).assert_not_called()
        check.assert_called_once()
        bundle, output = check.call_args.args
        self.assertEqual(bundle, Path("/bundle"))
        self.assertFalse(output.exists())
        self.assertEqual(check.call_args.kwargs, {})

    def test_serial_models_compile_in_dependency_order_and_fresh_directory(self):
        run = self.run_suite(["lean-models", "--jobs", "1"])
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

    def test_parallel_models_see_fresh_completed_imports_and_cover_serial_inventory(self):
        first_two = threading.Barrier(2)
        seen = []
        lock = threading.Lock()

        def compile_model(command, *, cwd, check, env):
            source, output = command[-1], command[-2]
            model = source.stem
            self.assertTrue(check)
            self.assertIn("-DwarningAsError=true", command)
            self.assertEqual(source, validate.ROOT / "proof" / f"{model}.lean")
            self.assertEqual(output, Path(env["LEAN_PATH"]) / f"{model}.olean")
            with lock:
                seen.append(output)
                index = len(seen)
            if index <= 2:
                first_two.wait(timeout=5)
            for dep in validate.MODEL_IMPORTS[model]:
                self.assertTrue(output.with_name(f"{dep}.olean").is_file())
            output.touch(exist_ok=False)

        with patch.object(validate.TIMINGS, "run", side_effect=compile_model), redirect_stdout(io.StringIO()):
            validate.main(["lean-models"])
        self.assertCountEqual([path.stem for path in seen], validate.MODELS)
        self.assertEqual(len({path.parent for path in seen}), 1)
        self.assertFalse(seen[0].parent.exists())

    def test_selected_models_build_transitive_and_shared_imports_once(self):
        for jobs in ("1", "2"):
            with self.subTest(jobs=jobs):
                run = self.run_suite(["lean-models", "--jobs", jobs, "--model", "ScalarWrapping",
                                      "--model", "CoreByteBoundsReuse", "--model", "ScalarWrapping"])
                self.assertCountEqual([c.args[0][-1].stem for c in run.call_args_list],
                                      ["CoreScalar", "CoreByteSlices", "ScalarBitOps",
                                       "CoreByteBoundsReuse", "ScalarWrapping"])

    def test_parallel_model_failure_stops_dependents_and_writes_failed_report(self):
        def fail_import(command, **kwargs):
            if command[-1].stem == "CoreByteSlices":
                raise subprocess.CalledProcessError(1, command)

        with tempfile.TemporaryDirectory() as folder, redirect_stdout(io.StringIO()), \
                patch.object(validate.TIMINGS, "run", side_effect=fail_import) as run:
            report = Path(folder) / "report.json"
            with self.assertRaises(subprocess.CalledProcessError):
                validate.main(["lean-models", "--model", "CoreByteBoundsReuse", "--timings-json", str(report)])
            self.assertCountEqual([c.args[0][-1].stem for c in run.call_args_list], ["CoreScalar", "CoreByteSlices"])
            self.assertFalse(Path(run.call_args.kwargs["env"]["LEAN_PATH"]).exists())
            record = json.loads(report.read_text())["records"][-1]
            self.assertEqual(record["status"], "failed")
            self.assertIn("CoreByteBoundsReuse", record["name"])

    def test_static_batches_publish_imports_and_preserve_flags(self):
        with tempfile.TemporaryDirectory() as folder:
            seen = {}

            def compile_model(command, *, env, check):
                model = Path(command[-1]).stem
                self.assertTrue(check)
                self.assertEqual(env["LEAN_PATH"], folder)
                self.assertIn("-DwarningAsError=true", command)
                self.assertIn("--root=proof", command)
                for dep in lean_models.IMPORTS.get(model, ()):
                    self.assertTrue(Path(folder, f"{dep}.olean").is_file(), model)
                if "-o" in command:
                    self.assertEqual(command[-2], Path(folder, f"{model}.olean"))
                    command[-2].touch(exist_ok=False)
                seen[model] = command

            with patch.object(lean_models.subprocess, "run", side_effect=compile_model) as run:
                for batch in lean_models.BATCHES:
                    lean_models.build(batch, Path(folder))
            names = [name for rows in lean_models.BATCHES.values() for name, _, _ in rows]
            self.assertEqual(run.call_count, len(names))
            self.assertCountEqual(names, seen.keys())
            self.assertEqual(seen["LiveWordFields"][1:4], ["-j1", "-M2048", "-DElab.async=false"])
            self.assertEqual(seen["LlbcFixedArray"][1], "-j1")
            self.assertNotIn("-o", seen["CoreScalarJs"])

    def test_ready_import_does_not_wait_for_unrelated_proof(self):
        started = threading.Event()

        def check(name):
            if name == "ScalarBitOps":
                started.set()
            if name == "CoreByteSlices":
                self.assertTrue(started.wait(timeout=5))

        lean_models.schedule(["CoreScalar", "CoreByteSlices", "ScalarBitOps"], 2, check)

    def test_static_batch_propagates_leaf_failure(self):
        def fail_leaf(command, **kwargs):
            if command[-1] == "proof/ScalarWrapping.lean":
                raise subprocess.CalledProcessError(17, command)

        with tempfile.TemporaryDirectory() as folder, \
                patch.object(lean_models.subprocess, "run", side_effect=fail_leaf):
            with self.assertRaises(subprocess.CalledProcessError) as raised:
                lean_models.build("core", Path(folder))
            self.assertEqual(raised.exception.returncode, 17)

    def test_invalid_combinations_fail_before_work(self):
        for argv in (["records"], ["lean-models", "--crate", "core"], ["unknown"],
                     ["rust", "--model", "CoreScalar"], ["rust", "--jobs", "1"],
                     ["lean-models", "--model", "CoreScalar", "--model", "unknown"],
                     ["lean-models", "--jobs", "0"], ["lean-models", "--jobs", "3"]):
            with self.subTest(argv=argv), patch.object(validate, "execute") as execute:
                with redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as error:
                    validate.main(argv)
                self.assertEqual(error.exception.code, 2)
                execute.assert_not_called()

    def test_integration_always_builds_first(self):
        for suite in ("scanner", "branching", "vec_sort", "differential", "records", "calls"):
            events = []
            with self.subTest(suite=suite), patch.object(validate, "extraction_env", return_value={}), \
                    patch.object(validate.TIMINGS, "run", side_effect=lambda *a, **k: events.append("build")):
                with patch.object(verify, "stage_scalar_runtimes", side_effect=lambda *a: events.append("stage")), \
                        patch.object(verify, f"verify_{suite}", side_effect=lambda *a: events.append("suite")):
                    with redirect_stdout(io.StringIO()):
                        validate.main([suite, "--aeneas-dir", "/test/bundle"])
            self.assertEqual(events, ["build", "stage", "suite"])

    def test_focused_syntax_suites_can_import_fresh_scalar_runtime(self):
        for suite in ("const_items", "ranges", "iterators", "closures", "collections", "unwrap"):
            with self.subTest(suite=suite), tempfile.TemporaryDirectory() as folder:
                root = Path(folder)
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
                        patch.object(validate, "extraction_env", return_value={}), \
                        patch.object(validate.TIMINGS, "run", side_effect=build), \
                        patch.object(verify, f"verify_{suite}", side_effect=run_suite), \
                        redirect_stdout(io.StringIO()):
                    validate.main([suite, "--aeneas-dir", "/test/bundle"])
                self.assertEqual(events, ["build", "suite"])

    def test_build_failure_prevents_suite_and_writes_failed_report(self):
        with tempfile.TemporaryDirectory() as folder:
            report = Path(folder) / "report.json"
            failure = subprocess.CalledProcessError(9, "build")
            with patch.object(validate, "extraction_env", return_value={}), \
                    patch.object(validate.TIMINGS, "run", side_effect=failure), patch.object(verify, "verify_records") as records:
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
        helpers = ["verify_llbc_unsigned", "verify_llbc_u8_switches", "verify_generated_scalars", "verify_scalar_core", "verify_calls", "verify_branching", "verify_signed_float", "verify_bit_ops", "verify_wrapping_checked", "verify_compare_not", "verify_assertions", "verify_decimal_step", "verify_u8_ops", "verify_u64_ops", "verify_byte_empty", "verify_const_items", "verify_ranges", "verify_iterators", "verify_closures", "verify_shared_closures", "verify_format_macro", "verify_collections", "verify_shared_vectors", "verify_text_maps", "verify_integer_to_string", "verify_vec_sort", "verify_unwrap", "verify_option_predicates", "verify_ord_methods", "verify_payload_enum", "verify_result_try", "verify_str_parse", "verify_generics", "verify_differential", "verify_scanner", "verify_compact_scanner",
                   "verify_typed_host", "verify_host_callbacks", "verify_numeric_enum", "verify_try_from_enum",
                   "verify_dom_rust_types", "verify_todo", "verify_compositions", "verify_records", "verify_quickstart",
                   "verify_examples", "verify_crates", "verify_certify_crate", "verify_explicit_units",
                   "verify_browser", "verify_shared_counter_browser",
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
            self.assertEqual(len(stages["verify_numeric_enum"].call_args.args), 3)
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
        [tasks] = [c for c in commands if "tools/verify_async.py" in c]
        self.assertEqual(tasks[3:], [Path("/bundle"), "--check-upstream", Path("/bundle"),
                                         "--both-profiles", "--proofs", "--mutations", "--chrome", "chrome"])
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
                                       audit[3] / "cli", audit[3] / "compact/replay",
                                       root / "target/emitter"])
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
    def test_legacy_row_is_independent_of_installed_shared_modules(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            dist, inputs, revised = root / "dist", root / "inputs", root / "revised"
            baseline = inputs / "benchmark-default"
            oracle = root / "target/legacy-reference/dist"
            replay = inputs / "compact/replay"
            for folder in (dist, baseline, oracle, replay, revised / "dist"):
                folder.mkdir(parents=True)
            marker = baseline / "selected-backend"
            marker.write_text("shared")
            for name in ("todo-app", "counter", "scalar", "scalar-add", "scanner"):
                for folder in (baseline, oracle):
                    (folder / f"{name}.mjs").write_text(name)
            for name in ("scalar", "scalar-add"):
                (dist / f"{name}.mjs").write_text(name)
            for folder in (dist, revised / "dist"):
                (folder / "todo-app.mjs").write_text("shared todo-app")
            for ext in ("mjs", "d.mts"):
                for path in (dist / f"counter.{ext}", dist / f"counter-shared-llbc.{ext}"):
                    path.write_text("shared counter")
                for path in (dist / f"scanner.{ext}", replay / f"scanner-llbc.{ext}"):
                    path.write_text("shared scanner")
            with patch.object(verify, "ROOT", root), patch.object(subprocess, "run") as run, \
                    patch.dict(os.environ, {"GITHUB_STEP_SUMMARY": ""}):
                def benchmark():
                    verify.benchmark_backends("chrome", False, revised, inputs)

                benchmark()
                bench = root / "target/bench"
                for name in ("counter", "todo-app", "scanner"):
                    self.assertEqual((bench / "default" / f"{name}.mjs").read_text(), name)
                    self.assertEqual((bench / "shared" / f"{name}.mjs").read_text(), "shared " + name)
                for path, message in [(baseline / "counter.mjs", "Changed historical"),
                                      (oracle / "scanner.mjs", "Changed historical"),
                                      (dist / "counter.d.mts", "Installed counter"),
                                      (dist / "scanner.mjs", "Installed scanner"),
                                      (dist / "todo-app.mjs", "Installed todo-app"),
                                      (marker, "Unexpected benchmark")]:
                    with self.subTest(path=path):
                        saved = path.read_bytes()
                        path.write_text("default")
                        with self.assertRaisesRegex(SystemExit, message):
                            benchmark()
                        path.write_bytes(saved)
                (dist / "default").mkdir()
                with self.assertRaisesRegex(SystemExit, "Unexpected benchmark"):
                    benchmark()
                run.assert_called_once()


class ScannerSelectionTests(unittest.TestCase):
    def test_native_and_unit_checks_keep_the_reference_separate(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            dist, temp = root / "dist", root / "fixtures"
            dist.mkdir()
            temp.mkdir()
            for name in ("scanner.mjs", "scanner.d.mts", "scalar.mjs", "scalar-add.mjs"):
                (dist / name).write_text(name)
            primary = root / "target/emitter/debug/llbc-emit-js"
            compact = root / "target/compact-scanner/debug/llbc-emit-js"
            legacy = root / "target/emitter/debug/llbc-emit-js-legacy-reference"
            oracle = root / "target/legacy-reference/dist/scanner.mjs"

            def emit(command, **kwargs):
                if command[0] == compact and command[1] == temp / "scanner.llbc":
                    self.assertEqual(command[3], root / "scanner-bindings.json")
                    for suffix in (".mjs", ".d.mts"):
                        command[2].with_suffix(suffix).write_text("scanner" + suffix)

            with patch.object(verify, "ROOT", root), patch.object(verify, "verify_byte_index"), \
                    patch.object(verify, "extract_fixture", side_effect=lambda name, *_: temp / f"{name}.llbc"), \
                    patch.object(verify, "run_scanner_unit_stage") as unit, \
                    patch.object(subprocess, "run", side_effect=emit) as run:
                verify.verify_scanner(root, {}, temp)
                self.assertEqual(unit.call_args.args[:3], (temp / "scanner-native",
                                 temp / "scanner-unit-llbc.mjs", oracle))
                commands = [call.args[0] for call in run.call_args_list]
                generated = {cmd[2]: cmd[0] for cmd in commands if cmd[0] in (primary, compact, legacy)}
                scanner = next(cmd for cmd in commands if cmd[1] == "tools/scanner.mjs")
                self.assertEqual(scanner[2:5], [temp / "scanner-native", dist / "scanner.mjs", oracle])
                self.assertEqual([generated[file] for file in scanner[5:-2]], [primary] * 2 + [legacy] * 2)
                guards = next(cmd for cmd in commands if cmd[1] == "tools/guard_order.mjs")
                self.assertEqual(guards[2], temp / "guard-order-native")
                self.assertEqual([generated[file] for file in guards[3:]],
                                 [primary] * 3 + [compact] * 3 + [legacy] * 3)
                (dist / "scanner.d.mts").write_text("drift")
                with self.assertRaisesRegex(SystemExit, "Installed scanner.d.mts"):
                    verify.verify_scanner(root, {}, temp)
                unit.assert_called_once()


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


class DomExamplesTests(unittest.TestCase):
    def test_fresh_host_per_batch_and_separate_site_per_crate(self):
        dom = verify_dom_examples
        with tempfile.TemporaryDirectory() as folder, redirect_stdout(io.StringIO()):
            root = Path(folder)
            (root / "dist").mkdir()
            (root / "dist/dom-idl.mjs").touch()
            for example, _, files, *_ in dom.EXAMPLES:
                page = root / "browser" / example
                page.mkdir(parents=True)
                for name in files:
                    (page / name).touch()

            def run(cmd, *, check, stdout=None, **kwargs):
                self.assertTrue(check)
                if stdout is not None:
                    stdout.write(cmd[-1])
                if Path(cmd[0]).name == "llbc-emit-js":
                    self.assertEqual(cmd[-1].read_text(), "bindings")

            with (patch.object(dom, "ROOT", root), patch.object(dom, "verify_example") as browser,
                  patch.object(dom, "check_dom_guards") as dom_guards,
                  patch.object(subprocess, "run", side_effect=run) as invoked):
                dom.verify(root, {}, root, "chrome", False)
                dom_guards.assert_called_once_with(root / "target/emitter/debug/llbc-emit-js",
                                                   root, root / "dom-examples-lean/dom-bindings.json")
                commands = [call.args[0] for call in invoked.call_args_list]
                self.assertEqual([cmd[-1] for cmd in commands if "--run" in cmd], ["bindings", "js"])
                self.assertEqual(len([cmd for cmd in commands if "-o" in cmd]), 6)
                self.assertEqual([call.kwargs["cwd"].name for call in invoked.call_args_list
                                  if Path(call.args[0][0]).name == "charon"],
                                 [example[0] for example in dom.EXAMPLES])
                self.assertEqual([cmd[2].stem for cmd in commands if Path(cmd[0]).name == "llbc-emit-js"],
                                 [example[0] for example in dom.EXAMPLES])
                for call, (example, *_) in zip(browser.call_args_list, dom.EXAMPLES, strict=True):
                    site = root / f"{example}-site"
                    self.assertEqual(call.args[0], site)
                    self.assertEqual((site / "dist/dom-checked.mjs").read_text(), "js")
                    self.assertFalse((site / "dist/scalar.mjs").exists())

                # A second batch must rebuild and fail closed even if the first host remains.
                invoked.side_effect = subprocess.CalledProcessError(1, "lean")
                with self.assertRaises(subprocess.CalledProcessError):
                    dom.verify(root, {}, root, "chrome", False)
                self.assertEqual(invoked.call_args.args[0][0], "lean")
                self.assertEqual(browser.call_count, len(dom.EXAMPLES))


class ProofAreaTests(unittest.TestCase):
    """PRs and main pushes run proof areas only when safe."""

    @classmethod
    def setUpClass(cls):
        # Share one pinned Lean parse of the tracked headers between graph checks.
        cls.importers = ci_areas.lean_importers()

    def tracked(self):
        return subprocess.run(["git", "ls-files", "-z"], cwd=ci_areas.ROOT, check=True,
                              capture_output=True).stdout.decode().split("\0")

    def test_quick_model_dependencies_match_lean_headers_and_serial_order(self):
        seen = set()
        for model in validate.MODELS:
            local = {name for name in validate.MODELS
                     if f"proof/{model}.lean" in self.importers.get(name, ())}
            self.assertCountEqual(validate.MODEL_IMPORTS[model], local, model)
            self.assertTrue(local <= seen, model)
            seen.add(model)

    def test_focused_aeneas_exporter_stages_local_imports_in_order(self):
        script = ci_areas.ROOT / "tools/cli_equivalence/aeneas_features/check.sh"
        steps = script.read_text().split("for name in ", 1)[1].split("; do", 1)[0]
        modules = steps.replace("\\", " ").split()
        self.assertEqual(modules[-1], "ExportAeneasScalar")
        files = {path.stem for path in (ci_areas.ROOT / "proof").glob("*.lean")}
        staged = set()
        for name in modules:
            self.assertIn(name, files)
            self.assertNotIn(name, staged)
            missing = {dep for dep in files - staged
                       if f"proof/{name}.lean" in self.importers.get(dep, ())}
            self.assertFalse(missing, f"{name} needs {sorted(missing)} before it")
            staged.add(name)

    def test_static_batches_match_headers_and_emit_local_imports(self):
        files = {path.stem for path in (ci_areas.ROOT / "proof").glob("*.lean")}
        emitted, seen = set(), set()
        for rows in lean_models.BATCHES.values():
            for name, _, emit in rows:
                self.assertNotIn(name, seen)
                self.assertIn(name, files)
                local = {dep for dep in files if f"proof/{name}.lean" in self.importers.get(dep, ())}
                self.assertCountEqual(lean_models.IMPORTS.get(name, ()), local, name)
                self.assertTrue(local <= emitted, name)
                if emit:
                    emitted.add(name)
                seen.add(name)
        self.assertTrue(set(lean_models.IMPORTS) <= seen)
        self.assertTrue(set(validate.MODELS) <= seen)

    def test_area_files_exist_and_lean_dependents_stay_inside(self):
        for name, area in ci_areas.AREAS.items():
            # verify.yml runs tools/proof_areas/<area>.sh for each selected area.
            self.assertEqual(area["script"], f"tools/proof_areas/{name}.sh")
            self.assertTrue((ci_areas.ROOT / area["script"]).is_file(), name)
            for path in area["files"]:
                self.assertTrue((ci_areas.ROOT / path).is_file(), path)
                self.assertEqual(ci_areas.area_of(path, self.importers), name, path)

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


if __name__ == "__main__":
    unittest.main()
