"""Negative controls on the actual odd-comparison package and saved kernel inventory."""
import gzip
import json
import unittest

import check_odd as check
from check_odd import ENTRY, MODEL, NS, lock


class OddAudit(unittest.TestCase):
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
        for name in ("gap_transport", "gap_trace", "odd_read_iff", "odd_comparison",
                     "odd_joint", "odd_root", "odd_mark", "odd_example",
                     "odd_refine", "prime_five", "first_atom"):
            self.assertIn(NS + name, reached)
        self.assertNotIn(check.FIELD, reached)
        self.assertIn(ENTRY, lock.closure(self.data, MODEL))

    def test_comparison_has_no_prime_filter(self):
        for term in ("OddComparison", "OddReadings", "EveryOddTrace", "RefineFlux",
                     "odd_comparison", "odd_root", "odd_read_iff", "refine_flux_iff"):
            scope = lock.closure(self.data, NS + term)
            for forbidden in ("PrimeEquation", "ReadingEdge", "CoverStep", "ImmediateImage"):
                with self.subTest(term=term, forbidden=forbidden):
                    self.assertNotIn(NS + forbidden, scope)

    def test_no_mixed_assumptions(self):
        for helper in ("odd_comparison", "odd_read_iff", "odd_root", "odd_joint"):
            scope = lock.closure(self.data, NS + helper)
            self.assertNotIn(NS + "odd_refine", scope)
            self.assertNotIn(NS + "RefineFlux", scope)
        self.assertIn(NS + "odd_mark", lock.closure(self.data, NS + "odd_example"))
        self.assertNotIn(NS + "OddComparison", lock.closure(self.data, NS + "odd_refine"))

    def test_extra_assumption(self):
        for premise in ("DistinctAxis", "EveryOddTrace", "PrimeEquation", "RefineFlux"):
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
        name = NS + "odd_first"
        step = list(self.data[name])
        step[3] = step[3] + ["External.arithmetic"]
        mutated = {**self.data, name: step, "External.arithmetic": ["External.arithmetic","theorem","",[]]}
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            lock.no_new_foundation(mutated, [ENTRY])

    def test_headers(self):
        src = (check.HERE / "OddTail.lean").read_text()
        for module in ("Lean", "Std", "Mathlib", "UnknownSupplier"):
            with self.subTest(module=module), self.assertRaises(ValueError):
                lock.local_header("import " + module + "\n" + src, {"AgreementStep", "RHCommutator"})

    def test_missing_record(self):
        state = json.loads(self.raw)
        state[1] = [a for a in state[1] if a[0] != NS + "odd_comparison"]
        with self.assertRaisesRegex(ValueError, "Duplicate or missing entry"):
            check.inventory(json.dumps(state).encode())


if __name__ == "__main__":
    unittest.main()
