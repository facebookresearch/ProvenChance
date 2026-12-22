# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Exercise the version-only rule against real frozen graphs and mutations."""

from __future__ import annotations

import copy
import json
import unittest

from contract_amendments import digest
from contracts import compare_frozen_snapshot
from contracts_version import VERSION_NAME, amend_snapshot, validate_metadata
from verification import ROOT, package_version, sha256


class VersionContractTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.metadata = json.loads((ROOT / "scripts/contracts-version.json").read_text())
        cls.originals = {}
        for name, entry in cls.metadata["baselines"].items():
            path = ROOT / "scripts" / name
            cls.originals[name] = json.loads(path.read_text())["snapshot"]
            assert sha256(path) == entry["predecessor_file_sha256"]

    @classmethod
    def tearDownClass(cls):
        for name, entry in cls.metadata["baselines"].items():
            assert sha256(ROOT / "scripts" / name) == entry["predecessor_file_sha256"]

    def fixture(self):
        name = "contracts-research.json"
        return name, copy.deepcopy(self.originals[name]), copy.deepcopy(self.metadata)

    def amend(self, name, snapshot, metadata=None):
        record = self.metadata if metadata is None else metadata
        return amend_snapshot(snapshot, record, name,
                              self.metadata["baselines"][name]["predecessor_file_sha256"],
                              package_version())

    def test_both_actual_predecessor_graphs(self):
        for name, original in self.originals.items():
            with self.subTest(baseline=name):
                amended, evidence = self.amend(name, original)
                declaration = next(d for d in original["declarations"] if d["name"] == VERSION_NAME)
                literal = declaration["body"]
                expected = copy.deepcopy(original)
                expected["expressions"][literal] = {"strVal": package_version()}
                self.assertEqual(amended, expected)
                self.assertEqual(compare_frozen_snapshot(amended, expected, name), [])
                self.assertTrue(evidence["literal_has_one_body_reference"])
                self.assertEqual(original, self.originals[name])

    def test_unrelated_model_body_is_rejected(self):
        name, original, _ = self.fixture()
        expected, _ = self.amend(name, original)
        actual = copy.deepcopy(expected)
        declaration = next(d for d in actual["declarations"]
                           if d["kind"] == "def" and "body" in d and d["name"] != VERSION_NAME)
        declaration["body"] = next(d["body"] for d in actual["declarations"] if d["name"] == VERSION_NAME)
        with self.assertRaises(RuntimeError):
            compare_frozen_snapshot(actual, expected, name)

    def test_theorem_type_is_rejected(self):
        name, original, _ = self.fixture()
        expected, _ = self.amend(name, original)
        actual = copy.deepcopy(expected)
        theorem = next(d for d in actual["declarations"] if d["kind"] == "thm")
        theorem["type"] = next(d["type"] for d in actual["declarations"] if d["name"] == VERSION_NAME)
        with self.assertRaises(RuntimeError):
            compare_frozen_snapshot(actual, expected, name)

    def test_wrong_actual_version_is_rejected(self):
        name, original, _ = self.fixture()
        expected, _ = self.amend(name, original)
        actual = copy.deepcopy(expected)
        declaration = next(d for d in actual["declarations"] if d["name"] == VERSION_NAME)
        actual["expressions"][declaration["body"]] = {"strVal": "0.4.0-rc.99"}
        with self.assertRaises(RuntimeError):
            compare_frozen_snapshot(actual, expected, name)

    def test_retiring_heads_is_rejected(self):
        name, original, _ = self.fixture()
        expected, _ = self.amend(name, original)
        actual = copy.deepcopy(expected)
        actual["headlines"] = []
        with self.assertRaises(RuntimeError):
            compare_frozen_snapshot(actual, expected, name)

    def test_wrong_predecessor_file_is_rejected(self):
        name, original, metadata = self.fixture()
        metadata["baselines"][name]["predecessor_file_sha256"] = "0" * 64
        with self.assertRaises(RuntimeError):
            self.amend(name, original, metadata)

    def test_changed_predecessor_snapshot_is_rejected(self):
        name, original, metadata = self.fixture()
        original["headlines"] = []
        with self.assertRaises(RuntimeError):
            self.amend(name, original, metadata)

    def test_other_definition_is_forbidden(self):
        _, _, metadata = self.fixture()
        metadata["declaration"] = [{"str": "Stochastic"}, {"str": "Program"}, {"str": "run"}]
        with self.assertRaises(RuntimeError):
            validate_metadata(metadata, package_version())

    def test_current_package_version_must_match(self):
        with self.assertRaises(RuntimeError):
            validate_metadata(self.metadata, "0.4.0-rc.99")

    def test_unrecorded_fields_and_baselines_are_forbidden(self):
        for field in ["model_changes", "weakened_theorems"]:
            metadata = copy.deepcopy(self.metadata)
            metadata[field] = []
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                validate_metadata(metadata, package_version())
        metadata = copy.deepcopy(self.metadata)
        metadata["baselines"]["contracts.json"] = next(iter(metadata["baselines"].values()))
        with self.assertRaises(RuntimeError):
            validate_metadata(metadata, package_version())

    def test_shared_definition_literal_is_forbidden(self):
        name, original, metadata = self.fixture()
        version = next(d for d in original["declarations"] if d["name"] == VERSION_NAME)
        other = next(d for d in original["declarations"]
                     if d["kind"] == "def" and "body" in d and d["name"] != VERSION_NAME)
        other["body"] = version["body"]
        metadata["baselines"][name]["predecessor_snapshot_sha256"] = digest(original)
        with self.assertRaisesRegex(RuntimeError, "shared by another definition"):
            self.amend(name, original, metadata)

    def test_shared_expression_literal_is_forbidden(self):
        name, original, metadata = self.fixture()
        version = next(d for d in original["declarations"] if d["name"] == VERSION_NAME)
        original["expressions"].append({"app": [version["body"], version["body"]]})
        metadata["baselines"][name]["predecessor_snapshot_sha256"] = digest(original)
        with self.assertRaisesRegex(RuntimeError, "shared by an expression"):
            self.amend(name, original, metadata)

    def test_literal_cannot_be_replaced_by_application(self):
        name, original, metadata = self.fixture()
        version = next(d for d in original["declarations"] if d["name"] == VERSION_NAME)
        original["expressions"][version["body"]] = {"app": [0, 0]}
        metadata["baselines"][name]["predecessor_snapshot_sha256"] = digest(original)
        with self.assertRaisesRegex(RuntimeError, "predecessor type or literal differs"):
            self.amend(name, original, metadata)


if __name__ == "__main__":
    unittest.main()
