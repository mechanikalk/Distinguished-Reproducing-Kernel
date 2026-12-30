"""Independent examples of the symmetry test and mutations of the saved proof."""
from fractions import Fraction
import gzip
import json
from math import comb
import unittest

import check_sectors as check


slots = [(j, i) for j in range(4) for i in range(j+1)]
turns = (1, 1j, -1, -1j)


def rotate(j, i):
    # Coefficients of ((3a-4b)/5)^(j-i) ((4a+3b)/5)^i.
    out = [Fraction(0)]*(j+1)
    for u in range(j-i+1):
        for v in range(i+1):
            left = comb(j-i, u)*3**(j-i-u)*(-4)**u
            right = comb(i, v)*4**(i-v)*3**v
            out[u+v] += Fraction(left*right, 5**j)
    return out


def incidence(j, i):
    return {(j, n) for n, a in enumerate(rotate(j, i)) if a}


def pairing(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def move(x):
    a, b = x
    return Fraction(3*a-4*b, 5), Fraction(4*a+3*b, 5)


def faces(q):
    return (1+q)**3, Fraction(1, (1-q)**3) if q != 1 else 0


class SymmetryTests(unittest.TestCase):
    def test_comparison_preserved(self):
        points = [(0, 0), (1, 0), (0, 1), (1, -3), (3, 4)]
        for x in points:
            for y in points:
                self.assertEqual(faces(pairing(x, y)), faces(pairing(move(x), move(y))))
        self.assertNotEqual(faces(pairing((2, 0), (2, 0))), faces(pairing((1, 0), (1, 0))))

    def test_two_phase_actions(self):
        # Values below have small exactly representable integer components.
        for j, i in slots:
            for k in range(4):
                central = sum(s.conjugate()**k*s**j for s in turns)
                transverse = sum(s.conjugate()**k*s**i for s in turns)
                self.assertEqual(central, 4*int(j == k))
                self.assertEqual(transverse, 4*int(i == k))

    def test_one_axis_is_insufficient(self):
        # A pure first-coordinate power survives every transverse turn
        # but acquires other coefficients under a joint symmetry.
        for j in range(1, 4):
            self.assertEqual(incidence(j, 0), {(j, k) for k in range(j+1)})

    def test_generate_order(self):
        for j, i in slots:
            moved = incidence(j, i)
            self.assertIn((j, 0), moved)
            self.assertEqual(set.union(*(incidence(*p) for p in moved)),
                             {(j, k) for k in range(j+1)})

    def test_subsets_of_coordinate_axes(self):
        images = {p: incidence(*p) for p in slots}
        stable = []
        for mask in range(1 << len(slots)):
            subset = {p for i, p in enumerate(slots) if mask & (1 << i)}
            if all(images[p] <= subset for p in subset):
                stable.append(subset)
                self.assertEqual(subset, {p for p in slots if p[0] in {j for j, _ in subset}})
        self.assertEqual(len(stable), 16)
        atoms = [s for s in stable if s and not any(t and t < s for t in stable)]
        self.assertEqual(sorted(map(len, atoms)), [1, 2, 3, 4])

    def test_second_reading(self):
        # With first reading 1, the first edge equation is 6(1-J) = label.
        sizes = [sum(k == j for k, _ in slots) for j in range(4)]
        readings = [1-Fraction(m*m-1, 6) for m in sizes]
        self.assertEqual(readings, [1, Fraction(1, 2), Fraction(-1, 3), Fraction(-3, 2)])
        self.assertEqual(len(set(readings)), len(sizes))


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "invariant splitting"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_circular_test(self):
        for name, target in [("SharedSpace", "SectionOrder"), ("SharedAtom", "SectionPower"),
                             ("PowerSpace", "SharedSpace"), ("SectorCensus", "ZLabel"),
                             ("particle_atoms", "ExchangeMode"), ("particle_generate", "SectorCensus")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [*data[n][3], check.NS + target]
            with self.assertRaisesRegex(ValueError, "Assumed|presupposes|Circular|Prescribed"):
                check.selection(data)

    def test_required_steps(self):
        for name, target in [("particle_sector_return", "particle_transfer_test"),
                             ("particle_transverse", "fix_realize"),
                             ("particle_space_split", "hs_phase_central"),
                             ("particle_space_columns", "aq_second"),
                             ("particle_space_recover", "particle_space_span"),
                             ("particle_generate", "particle_axis_generate"),
                             ("particle_atoms", "particle_generate"),
                             ("particle_sector_inclusion", "particle_space_test"),
                             ("particle_sector_census", "thermal_census_shape"),
                             ("particle_sector_profiles", "particle_exchange_separate"),
                             ("particle_sector_model", "particle_sector_return")]:
            n = check.NS + name
            data = {**self.data, n: list(self.data[n])}
            data[n][3] = [v for v in data[n][3] if not v.endswith("." + target)]
            with self.assertRaisesRegex(ValueError, "Missing dependency"):
                check.selection(data)


if __name__ == "__main__":
    unittest.main()
