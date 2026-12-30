"""Exact radius-one computations on a nonsingular short equation.

Both families see every insertion against the same original grid. The finite
line closure here does not certify independence over all boxes or fading.
"""
from itertools import accumulate, product
from pathlib import Path
from runpy import run_path
import unittest

source = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
A, B = -1, 1
AXIS = (-1, 0, 1)
BOX = set(product(AXIS, repeat=2))
POINTS = {(x, y) for x, y in BOX if source["error"](A, B, x, y) == 0}
SEEDS = [frozenset(x for x, keep in zip(AXIS, mask) if keep)
         for mask in product((False, True), repeat=3)]


def recover(seeds, pairs):
    """Every permitted common clearing in this box is 1."""
    found = seeds & {x for x, _ in pairs}
    while True:
        more = set(found)
        for x, y in product(found, repeat=2):
            for m, b in BOX:
                z = m*m - x - y
                if all((t, m*t+b) in pairs for t in (x, y, z)):
                    more.add(z)
        if more == found:
            return found
        found = more


def observe(p, i, row, total, a):
    assert p > 4 and p*(a+1) <= len(row)
    grid = {(x, y) for x in range(p) for y in range(p)
            if source["error"](A, B, x, y) % p == 0}
    n = p*(a+1)-1

    def stride(q):
        return sum((n+1-q*d)*row[d] for d in range(1, n//q+1))

    first, second = stride(p), stride(p*p)

    def read(cells):
        return total[n] - (p-len(cells)-i)*first + p*second

    base = read(grid)
    changes = {(x, y): base-read(grid-{(x % p, y % p)}) for x, y in BOX}
    detected = {pt for pt, change in changes.items() if abs(change) > a*a}
    return changes, detected


class Examples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = list(source["layers"](A, B))
        cls.totals = [list(accumulate(accumulate(row))) for row in cls.rows]

    def test_tangent_meets_the_other_seed(self):
        self.assertEqual(POINTS, {(x, y) for x in AXIS for y in (-1, 1)})
        self.assertTrue({1}.isdisjoint({-1}))
        self.assertIn(-1, recover({1}, POINTS) & recover({-1}, POINTS))
        self.assertEqual(1+1-1, 1**2)
        self.assertTrue({(1, 1), (-1, -1)} <= POINTS)

    def test_empty_has_no_line_outputs(self):
        for pairs in (POINTS, BOX, set()):
            self.assertFalse(recover(set(), pairs))

    def test_all_pairs_and_layers(self):
        true = {c: recover(c, POINTS) for c in SEEDS}
        for p in (5, 11, 23):
            for i, (row, total) in enumerate(zip(self.rows, self.totals)):
                for a in range(1, len(row)//p):
                    delta, pairs = observe(p, i, row, total, a)
                    value = p*total[a]
                    self.assertEqual(delta, {pt: value if pt in POINTS else 0 for pt in BOX})
                    loud = abs(value) > a*a
                    probed = {c: recover(c, pairs) for c in SEEDS}
                    for c, d in product(SEEDS, repeat=2):
                        self.assertEqual(probed[c] & probed[d], (true[c] & true[d]) if loud else set())

    def test_switches_on_the_same_prime(self):
        expected = {(6, 0): (22, False), (6, 1): (187, True),
                    (30, 0): (-1716, True), (30, 1): (462, False)}
        for (a, i), (value, common) in expected.items():
            delta, pairs = observe(11, i, self.rows[i], self.totals[i], a)
            self.assertEqual(delta[(1, 1)], value)
            self.assertEqual(-1 in (recover({1}, pairs) & recover({-1}, pairs)), common)


if __name__ == "__main__":
    unittest.main()
