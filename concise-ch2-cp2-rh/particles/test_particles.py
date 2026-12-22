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

    def test_full_support(self):
        for n in range(10):
            # Regenerate the normalized path. Include two further steps
            # to catch a spurious restart after the first zero.
            a = F(1)
            support = []
            for j in range(n + 4):
                if a:
                    support.append(j)
                a *= F(j*(j+2) - n*(n+2), (j+1)*(j+2))
            self.assertEqual(support, list(range(n+1)))

    def test_degree_readings(self):
        for radius in (0, F(1, 5), 1, F(3, 2), 2, 3, 4, 15):
            h = 1 + radius
            s, q = F(1, h), F(radius, h)
            weights = [s**3, 3*q*s**2, 3*q*q*s, q**3]
            raw = [1, 3*radius, 3*radius**2, radius**3]
            self.assertEqual(weights, [F(b, h**3) for b in raw])
            self.assertEqual(sum(weights), 1)
            self.assertEqual(weights == weights[::-1], 2*s == 1)
            self.assertEqual(weights[1] == weights[2], radius in (0, 1))
            for x in [0, 1, -1, 2, F(-2, 7)]:
                self.assertEqual(sum(b*x**j for j, b in enumerate(raw)), (1+x*radius)**3)

    def test_quarter_turns_alone_alias_the_next_degree(self):
        for x in (1, -1, 1j, -1j):
            self.assertEqual(x**4, 1)
        self.assertNotIn(2**4, [2**j for j in range(4)])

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
        for entry, model in zip(check.PUBLIC, check.MODELS, strict=True):
            self.assertEqual(self.args[entry], self.args[check.lock.ANCHOR])
            self.assertEqual(self.args[model], [])
            changed = dict(self.args)
            changed[entry] = [*changed[entry], "extra"]
            with self.assertRaisesRegex(ValueError, "Changed input"):
                check.lock.validate(self.data, changed, check.PUBLIC)

    def test_extra_foundation(self):
        for entry in check.PUBLIC:
            changed = {**self.data, entry: list(self.data[entry])}
            changed[entry][3] = [*changed[entry][3], "Nat"]
            self.assertIn("Nat", changed)
            with self.assertRaisesRegex(ValueError, "Additional host"):
                check.lock.no_new_foundation(changed, check.GENERAL)

    def test_selection_controls(self):
        for name, dependency, message in [
            ("SectionGain", "rpow_at", "presume an exponent"),
            ("SectionOrder", "RayLaw", "presume a degree"),
            ("ShellProjection", "ZCoeff", "independent"),
        ]:
            entry = check.NS + name
            dependency = next(n for n in self.data if n.endswith("." + dependency))
            modified = {**self.data, entry: list(self.data[entry])}
            modified[entry][3] = [*modified[entry][3], dependency]
            with self.assertRaisesRegex(ValueError, message):
                check.check_selection(modified)
        for name, removed in [
            ("particle_mode_return", "particle_spectrum"),
            ("particle_reversal", "line_at"),
            ("particle_gain_iff", "particle_gain_power"),
            ("particle_terminal", "particle_support"),
        ]:
            entry = check.NS + name
            modified = {**self.data, entry: list(self.data[entry])}
            modified[entry][3] = [n for n in modified[entry][3] if not n.endswith("." + removed)]
            with self.assertRaisesRegex(ValueError, "Missing proof dependency"):
                check.check_selection(modified)

    def test_imports(self):
        for m in ["Lean", "Mathlib", "Init", "Std", "ParticleShellModel"]:
            with self.assertRaises(ValueError):
                check.lock.local_header("import "+m+"\nset_option autoImplicit false", {"ParticleShell"})


if __name__ == "__main__":
    unittest.main()
