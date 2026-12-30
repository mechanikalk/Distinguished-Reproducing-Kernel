"""Negative controls on the actual agreement package and saved kernel inventory."""
import gzip
import json
import unittest

import check_agreement as check
from check_agreement import ENTRY, MODEL, NS, lock


class AgreementAudit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        rows, args, *_ = json.loads(cls.raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in args}

    def test_package(self):
        result = check.inventory(self.raw)
        self.assertEqual(result["other_helpers"], [])
        self.assertEqual(result["entry_theorems"], result["general_theorems"])
        reached = lock.closure(self.data, ENTRY)
        for name in ("gap_execute", "gap_change", "gap_detect", "gap_repeat",
                     "gap_stays_zero", "gap_norms", "prime_five", "first_atom"):
            self.assertIn(NS + name, reached)
        self.assertNotIn(check.FIELD, reached)
        self.assertIn(ENTRY, lock.closure(self.data, MODEL))

    def test_extra_assumption(self):
        for premise in ("DistinctAxis", "TraceAgreement", "PrimeEquation"):
            altered = self.args[ENTRY] + [["extra", True, premise, [NS + premise]]]
            with self.subTest(premise=premise), self.assertRaisesRegex(ValueError, "Changed input"):
                lock.validate(self.data, {**self.args, ENTRY: altered}, [ENTRY])

    def test_reversed_incidence(self):
        entry = list(self.data[ENTRY])
        entry[2] = entry[2].replace("Q k t ↔", "Q t k ↔", 1)
        with self.assertRaisesRegex(ValueError, "Changed input"):
            lock.validate({**self.data, ENTRY: entry}, self.args, [ENTRY])

    def test_unused_selection(self):
        entry = list(self.data[ENTRY])
        entry[3] = []
        with self.assertRaisesRegex(ValueError, "No path"):
            lock.validate({**self.data, ENTRY: entry}, self.args, [ENTRY])

    def test_changed_selection(self):
        name = NS + "SameViews"
        view = list(self.data[name])
        view[3] = view[3] + ["And"]
        with self.assertRaisesRegex(ValueError, "Changed selection"):
            lock.validate({**self.data, name: view}, self.args, [ENTRY])

    def test_transitive_dependency(self):
        name = NS + "gap_next"
        step = list(self.data[name])
        step[3] = step[3] + ["External.arithmetic"]
        mutated = {**self.data, name: step, "External.arithmetic": ["External.arithmetic","theorem","",[]]}
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            lock.no_new_foundation(mutated, [ENTRY])

    def test_headers(self):
        src = (check.HERE / "AgreementStep.lean").read_text()
        for module in ("Lean", "Std", "Mathlib", "UnknownSupplier"):
            with self.subTest(module=module), self.assertRaises(ValueError):
                lock.local_header("import " + module + "\n" + src, {"RHColumns"})

    def test_missing_record(self):
        state = json.loads(self.raw)
        state[1] = [a for a in state[1] if a[0] != NS + "gap_detect"]
        with self.assertRaisesRegex(ValueError, "Duplicate or missing entry"):
            check.inventory(json.dumps(state).encode())


if __name__ == "__main__":
    unittest.main()
