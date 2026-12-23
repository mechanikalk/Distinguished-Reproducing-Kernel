"""Offline regression tests. All mutations are in memory or in a temporary copy."""
import json
from unittest.mock import patch
import gzip
import shutil
import tempfile
import unittest
from pathlib import Path

import check


class ReviewTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data, cls.bodies = check.saved()
        local = json.loads(gzip.decompress((check.HERE / "audit/local.json.gz").read_bytes()))
        cls.local = {r[0] for r in local}

    def altered(self, name, field, value):
        copy = self.data.copy()
        row = list(copy[name])
        row[field] = value
        copy[name] = row
        return copy

    def test_weaker_conclusions_and_extra_inputs(self):
        for short in check.STATEMENTS:
            name = check.NS + short
            statement = self.data[name][2]
            for replacement in (statement + " ∨ True", "False → " + statement):
                with self.subTest(short=short, replacement=replacement[:12]):
                    with self.assertRaisesRegex(ValueError, "Changed full statement"):
                        check.validate(self.altered(name, 2, replacement), self.local)

    def test_elided_statement(self):
        name = check.NS + "thermal_feedback_from_datum"
        with self.assertRaisesRegex(ValueError, "Elided local term"):
            check.validate(self.altered(name, 2, self.data[name][2][:-70] + "⋯"), self.local)

    def test_missing_dependency(self):
        copy = self.data.copy()
        del copy[check.NS + "thermal_rebuild_detect"]
        with self.assertRaisesRegex(ValueError, "Missing dependency"):
            check.validate(copy, self.local)

    def test_model_leak(self):
        entry = check.NS + "thermal_feedback_from_datum"
        extra = self.data[entry][3] + [check.NS + "polar_closed"]
        with self.assertRaisesRegex(ValueError, "host dependency|Model in a general proof"):
            check.validate(self.altered(entry, 3, extra), self.local)

    def test_unused_declaration(self):
        with self.assertRaisesRegex(ValueError, "Unused local"):
            check.validate(self.data, self.local | {"unused"})

    def test_new_import_and_changed_proof(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for path in check.HERE.rglob("*.lean"):
                dest = root / path.relative_to(check.HERE)
                dest.parent.mkdir(exist_ok=True, parents=True)
                shutil.copyfile(path, dest)
            file = root / "ThermalReconstruction.lean"
            text = file.read_text()
            original = check.files(root)
            file.write_text(text.replace("polar_select given", "unverified given"))
            self.assertNotEqual(original, check.files(root))
            file.write_text("import Mathlib\n" + text)
            with self.assertRaisesRegex(ValueError, "Changed imports"):
                check.files(root)

    def test_joint_proof_needs_both_paths(self):
        goal = check.NS + "thermal_sight_from_datum"
        # Keep the printed conclusion intact and remove one proof dependency at a time.
        for short in ("thermal_exception_reach", "thermal_sight_stage", "thermal_stage_symmetry",
                      "thermal_stage_threshold"):
            with self.subTest(short=short):
                deps = self.data[goal][3].copy()
                deps.remove(check.NS + short)
                with self.assertRaisesRegex(ValueError, "Missing link to the exceptional case"):
                    check.validate(self.altered(goal, 3, deps), self.local)

    def test_first_occurrence_needs_absence_and_production(self):
        goal = check.NS + "thermal_three_from_datum"
        for short in ("thermal_second_no_blank", "thermal_pair_blank", "thermal_sight_stage",
                      "thermal_exception_reach"):
            with self.subTest(short=short):
                deps = self.data[goal][3].copy()
                deps.remove(check.NS + short)
                with self.assertRaisesRegex(ValueError, "Missing first-occurrence proof"):
                    check.validate(self.altered(goal, 3, deps), self.local)

    def test_all_witnesses_are_separate(self):
        for witness, theorem in check.WITNESSES.items():
            with self.subTest(theorem=theorem):
                model = check.NS + "polar_closed"
                self.assertNotIn(model, check.reachable(self.data, check.NS + theorem))
                direct = self.data[check.NS + witness][3]
                self.assertIn(check.NS + theorem, direct)
                self.assertIn(model, direct)

    def test_selection_and_witness_kind(self):
        for short in ("polar_select", "thermal_sight_witness", "thermal_stage_threshold"):
            with self.subTest(short=short), self.assertRaisesRegex(
                    ValueError, "Selection changed|Expected theorem|Unsupported declaration"):
                check.validate(self.altered(check.NS + short, 1, "axiom"), self.local)

    def test_printed_premise_survives_statement_repinning(self):
        # A changed datum must still fail if a new full statement hash is supplied.
        short = "thermal_sight_from_datum"
        name = check.NS + short
        altered = self.data[name][2].replace("∃ x y, Q x y", "∃ x y, Q y x", 1)
        with patch.dict(check.STATEMENTS, {short: check.sha256(altered.encode()).hexdigest()}):
            with self.assertRaisesRegex(ValueError, "Changed input"):
                check.validate(self.altered(name, 2, altered), self.local)

    def test_shared_project_exclusion(self):
        with self.assertRaisesRegex(ValueError, "Unrelated shared theorem"):
            check.validate(self.data, self.local, {check.NS + "polar_recover"})

    def test_offline_shared_input_hashes(self):
        for name in check.SUPPORT:
            with self.subTest(name=name), patch.dict(check.SUPPORT, {name: "damaged"}):
                with self.assertRaisesRegex(ValueError, "Unexpected shared dependency"):
                    check.saved()

    def test_manifest_must_be_pinned(self):
        with patch.object(check, "MANIFEST", "damaged"):
            with self.assertRaisesRegex(ValueError, "Source manifest changed"):
                check.saved()

    def test_readback(self):
        self.assertIn("PairedOutputs", self.bodies[check.resolve(self.data, "PairedAfter")])
        self.assertIn("IntrinsicSum", self.bodies[check.resolve(self.data, "ContactLevel")])
        self.assertNotIn(check.NS + "polar_closed", check.reachable(
            self.data, check.NS + "thermal_rebuild_from_datum"))


if __name__ == "__main__":
    unittest.main()
