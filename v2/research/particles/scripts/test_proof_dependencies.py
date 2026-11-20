#!/usr/bin/env python3
"""Adversarial regressions for the premise-dependency boundary."""
import copy
import hashlib
import unittest

from check_proof_dependencies import audit, require_verified_snapshot


class DependencyBoundaryTests(unittest.TestCase):
    def setUp(self):
        def declaration(name, module, references=(), prop=False):
            return {"name": name, "module": module, "kind": "theorem",
                    "type_references": [], "body_references": list(references),
                    "parameters": [{"is_proposition": prop}]}
        self.inventory = {"declarations": [
            declaration("Particles.Actual.result", "Particles.Actual", ["Particles.Helper.conditional"]),
            declaration("Particles.Helper.conditional", "Particles.Helper", prop=True),
            declaration("Particles.Unbridged.result", "Particles.Unbridged")]}
        self.sources = {"Particles/Actual.lean": b"reviewed actual proof",
                        "Particles/Helper.lean": b"reviewed generic conditional helper"}
        self.policy = {"scope": "test", "claim_roots": {"concrete_certificates": ["Particles.Actual.result"]},
                       "forbidden_modules": ["Particles.Unbridged"],
                       "forbidden_declarations": [], "restricted_modules": {},
                       "reviewed_callers": {"Particles.Helper.conditional": ["Particles.Actual.result"]},
                       "reviewed_sources": {p: hashlib.sha256(b).hexdigest()
                                            for p, b in self.sources.items()}}

    def run_audit(self):
        return audit(self.inventory, self.policy, self.sources.__getitem__, ["Particles.Actual.result"])

    def test_discharge_review_does_not_reject_every_conditional_helper(self):
        result = self.run_audit()
        self.assertEqual(result["local_declarations"], 2)
        self.assertEqual(result["claim_bundles"]["concrete_certificates"]["conditional_helpers"],
                         ["Particles.Helper.conditional"])

    def test_unused_import_is_not_a_dependency(self):
        self.assertEqual(self.run_audit()["unbridged_audit_dependencies"], 0)

    def test_transitive_body_dependency_is_rejected(self):
        self.inventory["declarations"][1]["body_references"].append("Particles.Unbridged.result")
        with self.assertRaisesRegex(RuntimeError, "Unbridged audit dependency"):
            self.run_audit()

    def test_hidden_type_dependency_is_rejected(self):
        self.inventory["declarations"][1]["type_references"].append("Particles.Unbridged.result")
        with self.assertRaisesRegex(RuntimeError, "Unbridged audit dependency"):
            self.run_audit()

    def test_generated_descendant_is_rejected(self):
        self.policy["forbidden_modules"] = []
        self.policy["forbidden_declarations"] = ["Particles.Unbridged"]
        self.inventory["declarations"][0]["body_references"].append("Particles.Unbridged.result")
        with self.assertRaisesRegex(RuntimeError, "Unbridged audit dependency"):
            self.run_audit()

    def test_new_same_module_caller_is_rejected(self):
        extra = copy.deepcopy(self.inventory["declarations"][0])
        extra.update(name="Particles.Helper.other", module="Particles.Helper")
        self.inventory["declarations"].append(extra)
        with self.assertRaisesRegex(RuntimeError, "Caller set changed"):
            self.run_audit()

    def test_changed_definition_body_requires_review(self):
        self.sources["Particles/Actual.lean"] = b"altered subtype or proof body"
        with self.assertRaisesRegex(RuntimeError, "Claim source changed"):
            self.run_audit()

    def test_missing_local_reference_is_rejected(self):
        self.inventory["declarations"][0]["body_references"].append("Particles.Missing.proof")
        with self.assertRaisesRegex(RuntimeError, "Missing compiled local declaration"):
            self.run_audit()

    def test_charge_definition_requires_review(self):
        self.policy["restricted_modules"]["Particles.Helper"] = ["Particles.Helper.centralCongruence"]
        with self.assertRaisesRegex(RuntimeError, "Unreviewed dependency"):
            self.run_audit()

    def test_certificate_cannot_escape_dependency_guard(self):
        self.policy["claim_roots"]["concrete_certificates"] = []
        with self.assertRaisesRegex(RuntimeError, "certificate and dependency-policy lists differ"):
            self.run_audit()

    def test_standalone_check_rejects_changed_sources(self):
        report = {"success": True, "source_digest": "old", "premise_inventory": {"sha256": "inventory"}}
        with self.assertRaisesRegex(RuntimeError, "Stale or unverified"):
            require_verified_snapshot(report, "new", "inventory")

    def test_standalone_check_rejects_changed_inventory(self):
        report = {"success": True, "source_digest": "source", "premise_inventory": {"sha256": "old"}}
        with self.assertRaisesRegex(RuntimeError, "Stale or unverified"):
            require_verified_snapshot(report, "source", "new")

    def test_standalone_check_accepts_verified_snapshot(self):
        report = {"success": True, "source_digest": "source", "premise_inventory": {"sha256": "inventory"}}
        require_verified_snapshot(report, "source", "inventory")


if __name__ == "__main__":
    unittest.main()
