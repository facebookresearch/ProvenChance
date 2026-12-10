# Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved. This source code is licensed under the license found in the LICENSE file in the root directory of this source tree.
"""Negative controls for exact recorded repairs and actual CLI report contracts."""

import copy
import json
import unittest

from contract_amendments import declaration_changes, digest, snapshot_declarations, verify_amendment
from contracts import CLI_REPORT_FUNCTIONS, compare_frozen_snapshot
from verification import ROOT


class RecordedRepairTests(unittest.TestCase):
    """Synthetic model graphs are unit inputs, never mathematical certificates."""

    def setUp(self):
        self.before = {
            "headlines": ["Fixture.model"],
            "universes": [{"zero": True}],
            "expressions": [{"const": {"name": [{"str": "Nat"}], "us": []}},
                            {"natVal": "2"}, {"natVal": "3"}],
            "declarations": [{"name": [{"str": "Fixture"}, {"str": "model"}],
                              "kind": "def", "metadata": {"safety": "safe"},
                              "level_params": [], "type": 0, "body": 1}]}
        self.after = copy.deepcopy(self.before)
        self.after["declarations"][0]["body"] = 2
        self.entry = {"predecessor_file_sha256": "a"*64,
                      "predecessor_snapshot_sha256": digest(self.before),
                      "snapshot_sha256": digest(self.after), "snapshot": copy.deepcopy(self.after),
                      "declaration_changes": declaration_changes(self.before, self.after),
                      "retired_generated_headlines": [],
                      "review": "Synthetic exact-repair unit control; no certification claim"}

    def verify(self, actual=None):
        return verify_amendment(self.before, actual or self.after, self.entry,
                                "fixture.json", "a"*64)

    def test_only_the_exact_recorded_model_change_is_accepted(self):
        self.assertEqual(self.verify()["changed_declarations"], 1)
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.verify(self.before)

    def test_smaller_unrecorded_model_value_is_rejected(self):
        actual = copy.deepcopy(self.after)
        actual["expressions"][2]["natVal"] = "1"
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.verify(actual)

    def test_another_predecessor_cannot_borrow_the_repair(self):
        self.entry["predecessor_file_sha256"] = "b"*64
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.verify()

    def test_rehashed_replacement_still_needs_the_complete_change_inventory(self):
        self.entry["declaration_changes"]["changed"] = []
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.verify()

    def test_unrecorded_retirement_is_rejected(self):
        self.entry["retired_generated_headlines"] = ["Fixture.model"]
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.verify()

    def test_rehashing_a_retired_theorem_does_not_authorize_its_removal(self):
        self.before["declarations"][0]["kind"] = "thm"
        self.after["headlines"] = []
        self.after["declarations"] = []
        self.entry.update({"predecessor_snapshot_sha256": digest(self.before),
                           "snapshot": copy.deepcopy(self.after),
                           "snapshot_sha256": digest(self.after),
                           "declaration_changes": declaration_changes(self.before, self.after),
                           "retired_generated_headlines": ["Fixture.model"]})
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.verify()

    def test_absent_review_reason_is_rejected(self):
        self.entry["review"] = " "
        with self.assertRaisesRegex(RuntimeError, "source contract changed"):
            self.verify()

    def test_declaration_change_report_is_independent_of_table_indices(self):
        renumbered = copy.deepcopy(self.before)
        renumbered["expressions"].insert(0, {"strVal": "unused unit input"})
        renumbered["declarations"][0]["type"] += 1
        renumbered["declarations"][0]["body"] += 1
        self.assertEqual(snapshot_declarations(self.before), snapshot_declarations(renumbered))

    def test_forward_expression_reference_is_rejected(self):
        invalid = copy.deepcopy(self.before)
        invalid["expressions"][0] = {"app": [1, 2]}
        with self.assertRaisesRegex(RuntimeError, "topologically ordered"):
            snapshot_declarations(invalid)


class ActualReportContractTests(unittest.TestCase):
    """Changing a real report body must fail even without a theorem-type change."""

    def test_each_actual_report_body_is_frozen(self):
        path = ROOT / "scripts/contracts-release-review.json"
        expected = json.loads(path.read_text())["snapshot"]
        self.assertTrue(CLI_REPORT_FUNCTIONS <= set(expected["headlines"]))
        for name in sorted(CLI_REPORT_FUNCTIONS):
            with self.subTest(report=name):
                actual = copy.deepcopy(expected)
                declaration = next(record for record in actual["declarations"]
                                   if ".".join(str(part.get("str", part.get("num")))
                                               for part in record["name"]) == name)
                self.assertIn("body", declaration)
                original = declaration["body"]
                declaration["body"] = (original + 1) % len(actual["expressions"])
                self.assertNotEqual(declaration["body"], original)
                with self.assertRaisesRegex(RuntimeError, "source contract changed"):
                    compare_frozen_snapshot(actual, expected, path.name)


if __name__ == "__main__":
    unittest.main()
