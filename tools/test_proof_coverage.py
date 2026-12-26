"""Tests for tools/proof_coverage.py on a small throwaway git repository."""
import contextlib
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import proof_coverage

CERTIFY = '''FIXTURES = [
    ("Loops", "tools/loop_fixture.rs", "crate", "Ns", ["rotate"]),
]
DEFAULT_EMITTER = set()
PER_EXPORT_AENEAS = set()
'''


class RoadmapTests(unittest.TestCase):
    def test_current_inventory_matches_registrations(self):
        profiles = proof_coverage.registered_exports()
        functions = proof_coverage.fixture_functions(profiles)
        counts = proof_coverage.registration_counts(functions, *profiles)
        text = (proof_coverage.ROOT / proof_coverage.ROADMAP).read_text()
        self.assertEqual(text, proof_coverage.roadmap_inventory(text, counts),
                         "Refresh the roadmap with python3 tools/proof_coverage.py --write")


class ProofCoverageTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.write("tools/verify.py", 'emit_fixture("feature", bundle)\n')
        self.write("tools/certify_aeneas_units.py", CERTIFY)
        self.write("tools/loop_fixture.rs", "pub fn rotate() {}\n")
        self.write("tools/feature.rs", "pub fn old() {}\nfn private() {}\n")
        self.write("browser-rust/js-dom/src/lib.rs", "fn dom_query(a: u32);\n")
        self.write("proof/BrowserBoundary.lean", '⟨"dom_query", [], .u32, .generated⟩\n')
        self.manifest = {"imports": {"dom_query": ["./dom-checked.mjs", "dom_query"]},
                         "host_signatures": {"dom_query": [["u32"], "u32"]}}
        manifest = patch.object(proof_coverage, "lean_bindings_manifest", return_value=self.manifest)
        manifest.start()
        self.addCleanup(manifest.stop)
        self.git("init", "-q")
        self.run_tool("--write")
        self.commit("base")
        self.base = self.git("rev-parse", "HEAD").strip()
        patcher = patch.object(proof_coverage, "ROOT", self.root)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.addCleanup(self.tmp.cleanup)

    def write(self, path, text):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(text)

    def git(self, *args):
        return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@t", *args], cwd=self.root,
                              check=True, capture_output=True, text=True).stdout

    def commit(self, message):
        self.git("add", "-A")
        self.git("commit", "-q", "-m", message)

    def run_tool(self, *args, env=None):
        err = io.StringIO()
        with patch.object(proof_coverage, "ROOT", self.root), patch.dict("os.environ", env or {}), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
            code = proof_coverage.main(list(args))
        return code, err.getvalue()

    def test_baseline_passes_and_measures(self):
        self.assertEqual(self.run_tool("--base", self.base), (0, ""))
        ledger = json.loads((self.root / "tools/proof_coverage.json").read_text())
        self.assertEqual(ledger, {"certified_percent": 50.0, "unproved": {"tools/feature.rs": ["old"]}})

    def test_json_splits_registrations_and_counts_overlap_once_in_the_ledger(self):
        self.write("tools/loop_fixture.rs", "pub fn rotate() {}\npub fn flip() {}\npub fn jump() {}\n")
        self.write("tools/certify_aeneas_units.py", '''
FIXTURES = [
    ("Loops", "tools/loop_fixture.rs", "crate", "Ns", ["rotate", "jump"], ["--flag"]),
    ("DefaultLoops", "tools/loop_fixture.rs", "crate", "Ns", ["rotate", "flip"]),
]
DEFAULT_EMITTER = {"DefaultLoops"}
PER_EXPORT_AENEAS = {"DefaultLoops"}
raise AssertionError("the inventory must never execute the certificate driver")
''')
        self.assertEqual(self.run_tool("--write"), (0, ""))
        ledger = self.root / proof_coverage.LEDGER
        before = ledger.read_bytes()
        self.assertEqual(json.loads(before), {"certified_percent": 75.0, "unproved": {"tools/feature.rs": ["old"]}})
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(proof_coverage.main(["--base", self.base, "--json"]), 0)
        report = json.loads(output.getvalue())
        self.assertEqual(report["certified"], 3)
        self.assertEqual(report["certified_percent"], 75.0)
        self.assertEqual(report["registrations"], {
            "feature_functions": 4, "default": 2, "compact": 2, "overlap": 1, "unique": 3, "unregistered": 1,
            "by_source": {
                "tools/feature.rs": {"feature_functions": 1, "default": 0, "compact": 0,
                                     "overlap": 0, "unique": 0, "unregistered": 1},
                "tools/loop_fixture.rs": {"feature_functions": 3, "default": 2, "compact": 2,
                                          "overlap": 1, "unique": 3, "unregistered": 0},
            },
        })
        self.assertEqual(ledger.read_bytes(), before)

    def test_invalid_profile_assignments_fail_before_rewriting_the_ledger(self):
        ledger = self.root / proof_coverage.LEDGER
        before = ledger.read_bytes()
        for text, reason in [
            (CERTIFY.replace("DEFAULT_EMITTER = set()", ""), "missing fixture settings"),
            (CERTIFY + "DEFAULT_EMITTER = set()\n", "duplicate fixture setting"),
            (CERTIFY.replace('"Loops"', '""'), "fixture names"),
            (CERTIFY.replace("DEFAULT_EMITTER = set()", 'DEFAULT_EMITTER = {"Absent"}'), "unknown fixtures"),
            (CERTIFY.replace("PER_EXPORT_AENEAS = set()", 'PER_EXPORT_AENEAS = {"Loops"}'),
             "PER_EXPORT_AENEAS requires DEFAULT_EMITTER"),
            (CERTIFY.replace('["rotate"]', '["rotate", "rotate"]'), "duplicate registration"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(SystemExit, reason):
                self.write("tools/certify_aeneas_units.py", text)
                self.run_tool("--write", env={"PROOF_EXEMPT": "1"})
            self.assertEqual(ledger.read_bytes(), before)

    def test_duplicate_export_across_fixtures_of_one_profile_fails(self):
        second = '    ("Other", "tools/loop_fixture.rs", "crate", "Ns", ["rotate"]),\n'
        for defaults in ["set()", '{"Loops", "Other"}']:
            text = CERTIFY.replace("\n]", "\n" + second + "]").replace("set()", defaults, 1)
            self.write("tools/certify_aeneas_units.py", text)
            with self.subTest(defaults=defaults), self.assertRaisesRegex(SystemExit, "duplicate registration"):
                self.run_tool("--base", self.base)

    def test_roadmap_inventory_updates_only_the_marked_section(self):
        path = self.root / proof_coverage.ROADMAP
        start, end = proof_coverage.BEGIN, proof_coverage.END
        original = f"before\n{start}\nold\n{end}\nafter\n"
        path.write_text(original)
        self.assertEqual(self.run_tool(), (0, ""))
        self.assertEqual(path.read_text(), original)
        self.assertEqual(self.run_tool("--write"), (0, ""))
        result = path.read_text()
        self.assertTrue(result.startswith(f"before\n{start}\n\n"))
        self.assertTrue(result.endswith(f"\n\n{end}\nafter\n"))
        self.assertIn("**1 of 2** public fixture functions (50.0%)", result)
        self.assertIn("(tools/feature.rs) | 1 |", result)
        self.assertNotIn("loop_fixture.rs", result)
        self.assertEqual(self.run_tool("--write"), (0, ""))
        self.assertEqual(path.read_text(), result)
        for broken in (start, end + start, original + end):
            path.write_text(broken)
            with self.assertRaisesRegex(ValueError, "inventory markers"):
                self.run_tool("--write")
            self.assertEqual(path.read_text(), broken)

    def test_new_uncertified_function_fails(self):
        self.write("tools/feature.rs", "pub fn old() {}\npub fn new() {}\n")
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("`new` is not certified", err)

    def test_regenerated_ledger_still_fails_against_base(self):
        self.write("tools/feature.rs", "pub fn old() {}\npub fn new() {}\n")
        self.run_tool("--write")
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("`new` was added to the unproved list", err)
        self.assertIn("certified share fell", err)

    def test_new_differential_fixture_counts(self):
        self.write("tools/extra.rs", "pub fn f() {}\n")
        self.write("tools/extra_native.rs", "fn main() {}\n")
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("tools/extra.rs: `f` is not certified", err)

    def test_certified_function_passes(self):
        self.write("tools/loop_fixture.rs", "pub fn rotate() {}\npub fn flip() {}\n")
        self.write("tools/certify_aeneas_units.py", CERTIFY.replace('["rotate"]', '["rotate", "flip"]'))
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("certified_percent is 50.0, measured 66.7", err)
        self.run_tool("--write")
        self.assertEqual(self.run_tool("--base", self.base), (0, ""))

    def test_stale_entry_must_be_removed(self):
        self.write("tools/feature.rs", "fn private() {}\n")
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("`old` no longer exists", err)

    def test_unguarded_dom_host_fails(self):
        self.write("browser-rust/js-dom/src/lib.rs", "fn dom_query(a: u32);\nfn dom_new(a: u32);\n")
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("`dom_new` is absent from the Lean DOM guard registry", err)

    def test_comment_does_not_create_a_guard_registration(self):
        self.write("browser-rust/js-dom/src/lib.rs", "fn dom_query(a: u32);\nfn dom_new(a: u32);\n")
        self.write("proof/BrowserBoundary.lean", '-- TODO: add ⟨"dom_new", [], .u32, .generated⟩\n')
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 1)
        self.assertIn("`dom_new` is absent from the Lean DOM guard registry", err)

    def test_registry_needs_matching_signature_and_guard_wrapper(self):
        self.manifest["host_signatures"] = {}
        with self.assertRaisesRegex(SystemExit, "imports and signatures do not match"):
            self.run_tool("--base", self.base)
        self.manifest["host_signatures"]["dom_query"] = [["u32"], "u32"]
        self.manifest["imports"]["dom_query"][0] = "./unguarded.mjs"
        with self.assertRaisesRegex(SystemExit, "Invalid Lean DOM binding registry entry"):
            self.run_tool("--base", self.base)

    def test_empty_signature_does_not_count_as_a_guard(self):
        for sig in [[[""], "u32"], [[], ""], [[True], "bool"]]:
            with self.subTest(sig=sig), self.assertRaisesRegex(SystemExit, "Invalid Lean DOM binding"):
                self.manifest["host_signatures"]["dom_query"] = sig
                self.run_tool("--base", self.base, env={"PROOF_EXEMPT": "1"})

    def test_exemption_downgrades_ratchet_only(self):
        self.write("tools/feature.rs", "pub fn old() {}\npub fn new() {}\n")
        self.run_tool("--write")
        code, err = self.run_tool("--base", self.base, env={"PROOF_EXEMPT": "1"})
        self.assertEqual(code, 0)
        self.assertIn("warning:", err)

    def test_commit_trailer_exempts(self):
        self.write("tools/feature.rs", "pub fn old() {}\npub fn renamed() {}\n")
        self.run_tool("--write")
        self.commit("Add a function\n\nProof-exempt: test only")
        code, err = self.run_tool("--base", self.base)
        self.assertEqual(code, 0)
        self.assertIn("Proof-exempt: test only", err)

    def test_trailer_needs_a_reason(self):
        self.write("tools/feature.rs", "pub fn old() {}\npub fn new() {}\n")
        self.run_tool("--write")
        self.commit("Add a function\n\nProof-exempt:")
        self.assertEqual(self.run_tool("--base", self.base)[0], 1)


class CertificateReportTests(unittest.TestCase):
    fixtures = [
        ("Unit", "local.rs", "", "", ["flip", "add"]),
        ("Direct", "local.rs", "", "", ["flip"]),
        ("Package", None, "", "", ["count"]),
    ]
    rows = [
        {"fixture": "Unit", "exports": ["flip", "add"], "mutations": [["add", "changed op"]]},
        {"fixture": "Direct", "exports": ["flip"], "mutations": [["flip", "removed guard"]]},
        {"fixture": "Package", "exports": ["count"], "mutations": [["count", "off by one"]]},
    ]

    def report(self, rows, **kwargs):
        from certificate_report import summarize
        functions = {("local.rs", name) for name in ("flip", "add", "unregistered")}
        return summarize(rows, self.fixtures, {"Direct", "Package"}, functions, **kwargs)

    def test_full_manifest_deduplicates_profiles_and_separates_registry_checks(self):
        self.assertEqual(self.report(self.rows, require_full=True), {
            "fixtures": 3, "exports": 4, "mutations": 3, "exports_without_mutations": ["Unit.flip"],
            "omitted_exports": [], "registry_exports": ["Package.count"],
            "local": {"feature_functions": 3, "shared_llbc": 1, "shared_aeneas": 2, "overlap": 1,
                      "unique": 2, "percent": 66.7},
        })

    def test_single_export_replay_cannot_supply_full_results(self):
        rows = [dict(self.rows[0], exports=["add"])]
        report = self.report(rows)
        self.assertEqual(report["omitted_exports"], ["Unit.flip", "Direct.flip", "Package.count"])
        self.assertEqual(report["local"]["unique"], 1)
        with self.assertRaisesRegex(ValueError, "incomplete fixture run"):
            self.report(rows, require_full=True)

    def test_invalid_results_cannot_inflate_the_summary(self):
        row = self.rows[0]
        cases = [
            [], {}, [{}], [row, row], [dict(row, fixture="Other")],
            *([dict(row, exports=bad)] for bad in ([], ["flip", "new"], ["add", "flip"], ["add", "add"])),
            *([dict(row, mutations=bad)] for bad in (
                None, [["new", "wrong"]], [["add", ""]], ["ab"], [["add"]], row["mutations"] * 2,
            )),
        ]
        for rows in cases:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                self.report(rows)


if __name__ == "__main__":
    unittest.main()
