"""The supplemental inventory describes checks without running them."""
from contextlib import redirect_stdout
import io
import json
import unittest
from unittest.mock import patch

import composition_coverage as coverage
import verify_syntax


class CompositionCoverageTests(unittest.TestCase):
    def test_live_names_and_exercise_paths(self):
        with patch("subprocess.run", side_effect=AssertionError("unexpected build")), \
                redirect_stdout(io.StringIO()) as output:
            coverage.main(["--json"])
        report = json.loads(output.getvalue())
        rows = report["sources"]
        generated = rows[coverage.GENERATOR]
        self.assertEqual(generated["native"], sorted(
            name for name, _ in coverage.verify_byte_predicates._compositions()))
        self.assertEqual(report["generated_functions"], len(generated["native"]))
        self.assertEqual(generated["case"], "byte_empty")
        self.assertEqual(
            {name for name in generated["native"] if name.startswith("bytes_count_")},
            {"bytes_count_plain_eq", "bytes_count_plain_ne", "bytes_count_shr_i32_lt",
             "bytes_count_shr_u32_le", "bytes_count_shl_usize_gt", "bytes_count_shl_u8_ge"},
        )
        for method in ("position", "rposition"):
            for source, forms in (
                ("bytes", ("eq_star", "ne_zero", "eq_u8", "ne_u8", "first_eq_u8", "first_ne_u8",
                           "outside_digits", "outside_continuation", "pair", "first_pair")),
                ("text", ("ne_ascii_zero", "eq_u8", "ne_u8", "outside_digits", "pair", "first_pair")),
            ):
                prefix = f"{source}_{method}_"
                self.assertEqual(
                    {name for name in generated["native"] if name.startswith(prefix)},
                    {prefix + form for form in forms},
                )
        self.assertEqual(
            {name for name in generated["native"] if name.startswith("bytes_sum_")},
            {f"bytes_sum_{width}_{form}" for width in ("u8", "u32", "usize")
             for form in ("copy", "deref")},
        )
        self.assertEqual(
            {name for name in generated["native"] if name.startswith("bytes_collect_")},
            {f"bytes_collect_{width}_{form}" for width in ("u8", "u32")
             for form in ("copy", "deref")},
        )
        names = generated["native"]
        expected = {name.replace("_", "_copied_", 1) for name in names
                    if name.startswith(("bytes_any_", "bytes_all_", "text_any_", "text_all_"))}
        self.assertEqual({name for name in names if "_copied_" in name}, expected)
        chars = rows["tools/char_loops.rs"]
        self.assertEqual(chars["case"], "collections")
        self.assertEqual(chars["native_targets"], list(coverage.BOTH))
        self.assertTrue({"first", "last", "first_or_question", "starts_with_digit"} <= set(chars["native"]))
        self.assertEqual(chars["unselected"], [])
        loops = rows["tools/cli_equivalence/vector_loops.rs"]
        self.assertIn("plain", loops["native"])
        self.assertIn("doubled_slots", loops["native"])
        self.assertIn("bump", rows["tools/cli_equivalence/mutable_slot.rs"]["native"])
        self.assertNotIn("bump", rows["tools/cli_equivalence/mutable_vector.rs"]["native"])
        for row in rows.values():
            self.assertIn(row["case"], verify_syntax.CASES)
            self.assertIn("--case " + row["case"], report["command"])

    def test_generated_count_follows_the_live_generator(self):
        cases = [("new_case", "pub fn new_case() {}")]
        with patch.object(coverage.verify_byte_predicates, "_compositions", return_value=iter(cases)):
            report = coverage.inventory()
        self.assertEqual(report["generated_functions"], 1)
        self.assertEqual(report["sources"][coverage.GENERATOR]["native"], ["new_case"])

    def test_registration_is_source_specific_and_counts_overlap_once(self):
        source = "tools/char_loops.rs"
        both = (source, "digest")
        unrelated = ("tools/other.rs", "sum")
        with patch.object(coverage.proof_coverage, "registered_exports",
                          return_value=({both, unrelated}, {both})):
            report = coverage.inventory()
        row = report["sources"][source]
        self.assertEqual(row["llbc_registered"], ["digest"])
        self.assertEqual(row["scalar_unit_registered"], ["digest"])
        self.assertEqual(report["registered"], 1)


if __name__ == "__main__":
    unittest.main()
