#!/usr/bin/env python3
"""Regression tests for candidate-ledger provenance and reporting guards.

These tests validate the real ledger, then change copies in memory. They do not
edit evidence, run Lean, or establish theorem truth; the Lean/axiom audit remains
a separate prerequisite of the candidate-tests target.
"""
from copy import deepcopy
import json
import re
import unittest

import check_candidate_tests as checker


class CandidateLedgerTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.ledger = json.loads(checker.REGISTRY.read_text())

    def setUp(self):
        self.data = deepcopy(self.ledger)

    def first_entry(self, predicate):
        return next(entry for entry in self.data["candidates"] if predicate(entry))

    def assert_rejected(self, message):
        with self.assertRaisesRegex(ValueError, re.escape(message)):
            checker.validate(self.data)

    def test_actual_ledger_is_valid(self):
        report = checker.validate(self.data)
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["candidates"], len(self.data["candidates"]))
        self.assertEqual(report["test_groups"], len(self.data["tests"]))
        self.assertEqual(report["lean_audit"], "not_requested")
        self.assertIn("no exhaustive classification", report["scope"])

    def test_acceptance_requires_witness(self):
        entry = self.first_entry(lambda entry: entry["result"] == "acceptance")
        for missing in (True, False):
            with self.subTest(missing=missing):
                if missing:
                    entry.pop("witness", None)
                else:
                    entry["witness"] = {}
                self.assert_rejected("acceptance requires an actual witness")

    def test_closed_entry_cannot_retain_unresolved_conditions(self):
        entry = self.first_entry(lambda entry: entry["application"] == "closed")
        entry["application_conditions"] = ["Unproved transport identification"]
        self.assert_rejected("unresolved conditions cannot be reported closed")

    def test_proof_check_must_be_registered(self):
        entry = self.first_entry(lambda entry: bool(entry["proofs"]))
        fake_check = "checks/UnregisteredCandidateLedgerRegression.lean"
        self.assertNotIn(fake_check, checker.registered_checks())
        entry["proofs"][0]["check"] = fake_check
        self.assert_rejected("unregistered check " + fake_check)

    def test_registered_check_must_print_referenced_theorem(self):
        entry = self.first_entry(lambda entry: bool(entry["proofs"]))
        proof = entry["proofs"][0]
        leaf = proof["declaration"].rsplit(".", 1)[-1]
        # Preserve the real theorem and use another real, registered check.
        # This isolates the theorem-to-report link from registration/existence.
        for path, count in checker.registered_checks().items():
            reports = re.findall(
                r"^#print\s+axioms\s+(\S+)",
                (checker.ROOT / path).read_text(), re.M,
            )
            if len(reports) == count and all(
                report.rsplit(".", 1)[-1] != leaf for report in reports
            ):
                proof["check"] = path
                break
        else:
            self.fail("No independent registered check available for this regression")
        self.assert_rejected("theorem has no registered axiom report: " + leaf)

    def test_duplicate_candidate_ids_are_rejected(self):
        self.data["candidates"].append(deepcopy(self.data["candidates"][0]))
        self.assert_rejected("Duplicate candidate id")

    def test_duplicate_test_ids_are_rejected(self):
        self.data["tests"].append(deepcopy(self.data["tests"][0]))
        self.assert_rejected("Duplicate test id")

    def test_changed_source_hash_requires_review(self):
        source = next(iter(self.data["source_sha256"]))
        original = self.data["source_sha256"][source]
        self.data["source_sha256"][source] = (
            ("1" if original[0] == "0" else "0") + original[1:]
        )
        self.assert_rejected(
            "Source changed; review its candidate entries before refreshing provenance: "
            + source
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
