"""Offline regression tests. All mutations are in memory or in a temporary copy."""
import json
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

    def test_readback(self):
        self.assertIn("PairedOutputs", self.bodies[check.resolve(self.data, "PairedAfter")])
        self.assertIn("IntrinsicSum", self.bodies[check.resolve(self.data, "ContactLevel")])
        self.assertNotIn(check.NS + "polar_closed", check.reachable(
            self.data, check.NS + "thermal_rebuild_from_datum"))


if __name__ == "__main__":
    unittest.main()
