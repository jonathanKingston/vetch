"""Fast checks for upstream evidence admission without a second Charon bundle."""

from copy import deepcopy
import hashlib
from pathlib import Path
import tempfile
import unittest

import validate_async_llbc as evidence


class AsyncLlbcTests(unittest.TestCase):
    def setUp(self):
        self.text = "pub async fn add(x: u32) -> u32 { x }\n"
        self.file = {"id": 0, "name": {"Local": "input.rs"}, "crate_name": evidence.CRATE,
                     "contents": self.text}
        self.table = {"crate_name": evidence.CRATE, "preset": "Aeneas",
                      "runtime_checks": {"overflow_checks": True}, "files": [self.file],
                      "fun_decls": []}
        self.doc = {"charon_version": evidence.VERSION, "has_errors": False,
                    "translated": self.table}
        self.plan = {"schema": 1, "source_sha256": hashlib.sha256(self.text.encode()).hexdigest(),
                     "tasks": [{"name": "add", "input": "x", "kind": "noawait", "ops": []}],
                     "synchronous": [], "synchronous_ops": {}}

    def test_normalized_source_is_bound_to_the_exact_bytes(self):
        with tempfile.TemporaryDirectory() as temp:
            original = Path(temp) / "input.rs"
            for data in (self.text.encode(), self.text.replace("\n", "\r\n").encode(),
                         self.text.encode("utf-8-sig")):
                original.write_bytes(data)
                digest = hashlib.sha256(data).hexdigest()
                evidence.check_source(self.file, digest, original)
                with self.assertRaisesRegex(ValueError, "source differs"):
                    evidence.check_source({**self.file, "contents": self.text + " "}, digest, original)
                with self.assertRaisesRegex(ValueError, "digest mismatch"):
                    evidence.check_source(self.file, "0" * 64, original)

    def test_ambiguous_json_keys_and_generated_export_names(self):
        with tempfile.TemporaryDirectory() as temp:
            fixture = Path(temp) / "aliased.llbc"
            fixture.write_text('{"has_errors":true,"has_errors":false}')
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                evidence.read(fixture)
        for name in ("add", "add_step", "add_wake", "add_register"):
            plan = dict(self.plan, synchronous=[name], synchronous_ops={name: []})
            with self.assertRaisesRegex(ValueError, "duplicate async plan definition"):
                evidence.reference_source(self.doc, plan)

    def test_reject_partial_and_wrong_versions_before_extraction(self):
        for change in ({"has_errors": True}, {"has_errors": 0}, {"charon_version": "0.1.336"}):
            with self.assertRaisesRegex(ValueError, "expected a complete"):
                evidence.reference_source({**self.doc, **change}, self.plan)

    def test_only_source_trivia_is_ignored_in_the_reference_comparison(self):
        self.table["fun_decls"].append({"span": 1, "body": {"SetDiscriminant": [0, 3]}})
        other = deepcopy(self.doc)
        changed = other["translated"]["fun_decls"][0]
        changed["span"] = 5
        key = evidence.semantic_document
        self.assertEqual(key(self.doc), key(other))
        changed["body"]["SetDiscriminant"][1] = 1
        self.assertNotEqual(key(self.doc), key(other))
        changed["body"]["SetDiscriminant"][1] = 3
        changed["body"]["Transmute"] = {}
        self.assertNotEqual(key(self.doc), key(other))
