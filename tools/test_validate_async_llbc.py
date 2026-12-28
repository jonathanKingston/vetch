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
        self.doc = {"charon_version": "0.1.341", "has_errors": False,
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

    def indexed(self):
        self.doc["charon_version"] = evidence.INDEXED
        self.table.update(type_decls=[], trait_decls=[], trait_impls=[], global_decls=[])
        name = {"Untagged": {"parent": None, "elem": {"Ident": ["add", 0]}}}
        self.table["fun_decls"] = [
            {"Err": {"reason": "NotUsed", "name": name}},
            {"Ok": {"def_id": 1, "item_meta": {"name": name, "has_errors": False}}},
        ]
        return self.table["fun_decls"]

    def test_indexed_view_preserves_wire_indices_and_raw_reference(self):
        slots = self.indexed()
        before = evidence.semantic_document(self.doc)
        view = evidence.declarations(self.doc)
        self.assertIsNone(view["fun_decls"][0])
        self.assertIs(evidence.declaration(view, "Fun", 1), slots[1]["Ok"])
        with self.assertRaisesRegex(ValueError, "invalid Fun declaration"):
            evidence.declaration(view, "Fun", 0)
        self.assertEqual(before, evidence.semantic_document(self.doc))
        view["fun_decls"][1]["body"] = {"Return": []}
        self.assertNotEqual(before, evidence.semantic_document(self.doc))
        del slots[1]["Ok"]["body"]
        slots[0]["Err"]["reason"] = "Failed"
        self.assertNotEqual(before, evidence.semantic_document(self.doc))

    def test_indexed_errors_and_mixed_schemas_are_not_empty_slots(self):
        slots = self.indexed()
        item = slots[1]["Ok"]
        for bad in [None, {}, item, {"Ok": item, "Err": None}, {"Err": {"reason": "NotUsed"}},
                    {"Err": {"reason": "Failed", "name": {}}}, {"Ok": {**item, "def_id": True}},
                    {"Ok": {**item, "def_id": 0}}, {"Ok": {**item, "item_meta": {"has_errors": True}}}]:
            with self.subTest(slot=bad), self.assertRaises(ValueError):
                slots[1] = bad
                evidence.declarations(self.doc)
        slots[1] = {"Ok": item}
        self.table["item_names"] = []
        with self.assertRaisesRegex(ValueError, "mixed upstream"):
            evidence.declarations(self.doc)
        self.doc["charon_version"] = "0.1.341"
        self.table["fun_decls"] = [None, item]
        with self.assertRaisesRegex(ValueError, "unresolved Fun"):
            evidence.declaration(evidence.declarations(self.doc), "Fun", 1)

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
