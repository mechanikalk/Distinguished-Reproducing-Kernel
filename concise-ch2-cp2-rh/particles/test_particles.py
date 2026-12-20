"""Check the scope of the radial comparison and the saved proof."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_particles as check


class RadialChecks(unittest.TestCase):
    def test_next_coefficient(self):
        for j in range(9):
            k = j + 1
            pairs = len({(x, y) for x in range(k) for y in range(k)})
            for label in [0, 3, 8, 15, 24, F(3, 2), pairs - 1, pairs]:
                for incoming in (0, 1, -2, F(5, 7)):
                    outgoing = F((j*(j+2)-label)*incoming, k*(k+1))
                    self.assertEqual((k+1)*(j*incoming-k*outgoing), label*incoming)
                    self.assertEqual(outgoing == 0, incoming == 0 or label+1 == pairs)
            spread = F(1, k)
            self.assertEqual(2*spread == 1, j == 1)
            self.assertEqual(k*pairs*spread, pairs)

    def test_count_alone_has_no_cubic_cutoff(self):
        self.assertEqual([(j+1)**2 - 1 for j in range(5)], [0, 3, 8, 15, 24])
        self.assertEqual(4*6, 24)


class DependencyChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(cls.raw)
        rows, records, *_ = json.loads(cls.raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_public_input(self):
        entry = check.PUBLIC[0]
        self.assertEqual(self.args[entry], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        changed = dict(self.args)
        changed[entry] = [*changed[entry], "extra"]
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, changed, check.PUBLIC)

    def test_extra_foundation(self):
        entry = check.PUBLIC[0]
        changed = {**self.data, entry: list(self.data[entry])}
        changed[entry][3] = [*changed[entry][3], "Nat"]
        self.assertIn("Nat", changed)
        with self.assertRaisesRegex(ValueError, "Additional host"):
            check.lock.no_new_foundation(changed, check.GENERAL)

    def test_imports(self):
        for m in ["Lean", "Mathlib", "Init", "Std", "ParticleShellModel"]:
            with self.assertRaises(ValueError):
                check.lock.local_header("import "+m+"\nset_option autoImplicit false", {"ParticleShell"})


if __name__ == "__main__":
    unittest.main()
