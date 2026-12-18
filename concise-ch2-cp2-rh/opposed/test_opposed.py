"""Evaluate the crossed contact test on finite tables, including repeated rows."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "audit"))
from test_axisread_examples import direct
from test_recenter_examples import all_edges, components
from test_reread_examples import directions


def compare(rows):
    pts = range(len(rows))
    axes = directions(rows)
    cells = list(product(pts, repeat=2))
    columns = [{i for i in pts if j in rows[i]} for j in pts]

    def motions(side):
        # Onto partners ensure all the images of one input have the
        # same row (on the left) or column (on the right).
        def at(x):
            choices = [i for i in pts if all((x in a) == (i in a) for a in axes)]
            for mask in range(1, 1 << len(choices)):
                out = tuple(i for k, i in enumerate(choices) if mask >> k & 1)
                if all(side[i] == side[out[0]] for i in out):
                    yield out
        for move in product(*(at(x) for x in pts)):
            if set().union(*move) == set(pts):
                yield move

    pairs = [(H, G) for H, G in product(motions(rows), motions(columns))
             if all((x in rows[z]) == (j in rows[i])
                    for z, x in cells for i in H[z] for j in G[x])]
    assert pairs

    @lru_cache(None)
    def images(z, x):
        return {(i, j) for A, B in pairs for i in A[z] for j in B[x]}

    @lru_cache(None)
    def active(z, x, uniform=True):
        probes = images(z, x) if uniform else [(z, x)]
        for H, G in pairs:
            def crossed(i, j):
                return all(v in rows[u] for u in H[i] for v in pts if j in G[v])
            def twice(i, j):
                return all(j in rows[b] for u in H[i] for b in H[u])
            # Check both readings on every tested image.
            if not all(crossed(i, j) == twice(i, j) for i, j in probes):
                raise AssertionError("Forward and backward readings disagree")
            if all(crossed(i, j) for i, j in probes):
                return True
        return False

    blocks = components(all_edges(rows))
    def reconstructed(x, k):
        block = blocks[x, k]
        if not any(not rows[o] for d, o in block):
            return set()
        return {t for r, z in block if r == x and (not (rows[x] & axes[z]) or active(z, x))
                for t in columns[z]}

    return all(rows[k] == reconstructed(x, k) for x, k in cells), active


class OpposedTests(unittest.TestCase):
    def test_all_small_tables(self):
        count = 0
        for n in range(4):
            for bits in range(1 << (n*n)):
                rows = [{j for j in range(n) if bits >> (n*i+j) & 1} for i in range(n)]
                actual, active = compare(rows)
                self.assertEqual(actual, direct(rows), (n, bits))
                self.assertEqual(actual, bits == 0)
                count += 1
        self.assertEqual(count, 531)

    def test_original_cell_is_weaker(self):
        # All simultaneous permutations of the three positive labels
        # are paired. A permutation fixing 0 can exchange 1 and 2.
        rows = [{0}, {1}, {2}, set()]
        actual, active = compare(rows)
        self.assertFalse(actual)
        self.assertTrue(active(0, 1, False))
        self.assertFalse(active(0, 1))
        self.assertTrue(active(0, 0))

    def test_quiet_and_detected(self):
        _, active = compare([{0, 1}, {0, 1}, set()])
        self.assertTrue(active(0, 1))
        self.assertFalse(active(0, 2))

    def test_negative_cell(self):
        # The scalar pair acts by s and 1/conj(s), respectively.
        # An inverse step on the second input is multiplication by conj(s).
        def mul(x, y):
            a, b = x
            c, d = y
            return (a*c-b*d, a*d+b*c)

        def star(x):
            return (x[0], -x[1])

        for s in ((0, 1), (0, -1)):
            self.assertEqual(mul(s, s), (-1, 0))
            for a, b in product(range(-3, 4), repeat=2):
                if not a and not b:
                    continue
                n = a*a+b*b
                i, j = (a, b), (F(-a, n), F(-b, n))
                self.assertEqual(mul(i, star(j)), (-1, 0))
                u, v = mul(s, i), mul(star(s), j)
                self.assertEqual(mul(u, star(v)), (1, 0))


if __name__ == "__main__":
    unittest.main()
