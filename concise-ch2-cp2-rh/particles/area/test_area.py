"""Exact examples for the signed area comparison. No proof data are supplied."""
import gzip
import json
from itertools import product
from pathlib import Path
import sys
import unittest

import check_area as check

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tripod"))
from test_tripod import (
    BLANK, HALF, IDENTITY, ONE, Q, SAMPLES, THIRD, TWO, U, V, ZERO, Scalar,
    add, adjoint, matmul, matrix, negate, orbit, partner, perpendicular,
    read, scale, seed, step,
)

E, F = (ONE, ZERO), (ZERO, ONE)
THREE = Scalar(3)
POINTS = ((ZERO, ZERO), E, F, (U, Q), (-Q, V), (ONE+Q, TWO))


def area(x, y):
    return x[0]*y[1] + (-(x[1]*y[0]))


def polar(h, x, y):
    return read(h, x[0]+y[0], x[1]+y[1]) + (-read(h, *x)) + (-read(h, *y))


def apply(a, x):
    return tuple(u*x[0]+v*x[1] for u, v in a)


def length2(x):
    return sum((u*u.star() for u in x), ZERO)


class AreaTests(unittest.TestCase):
    def test_two_probes_recover_each_output(self):
        for h in (seed(Q), (V, U+Q, ONE), (ZERO, ZERO, ONE)):
            for x, y in product(POINTS, repeat=2):
                z = polar(h, x, F), -polar(h, x, E)
                self.assertEqual(z, apply(matrix(h), x))
                self.assertEqual(area(z, y), polar(h, x, y))
                # Adding x survives every diagonal test. An independent probe detects it.
                shifted = apply(add(matrix(h), IDENTITY), x)
                self.assertEqual(area(shifted, x), TWO*read(h, *x))
                self.assertEqual(area(shifted, y) == polar(h, x, y), area(x, y) == ZERO)

    def test_both_cycle_orders(self):
        for h in product((ZERO, ONE, U, Q, -HALF), repeat=3):
            for u, v in ((U, V), (V, U)):
                rot = ((u, ZERO), (ZERO, v))
                g = step(h, u, v)
                a, b, c = map(matrix, (h, g, step(g, u, v)))
                self.assertEqual(matmul(rot, a), matmul(b, rot))
                ab = matmul(a, b)
                anti = add(ab, matmul(b, a))
                j = h[1]
                self.assertEqual(add(matmul(a, a), anti), scale(THREE*j*j, IDENTITY))
                # The same defect measures failure of the ordered product to close.
                self.assertEqual(ab, add(scale((v+(-u))*j, c), matmul(anti, rot)))

    def test_two_readings_of_one_triple(self):
        # The common probe recovers the second argument but loses the
        # distinction between first factors. The full tables keep it.
        common = (ONE, ONE)
        for c in (Q, -Q):
            tables, slices = set(), set()
            for i, h in product((0, 1), orbit(seed(c))):
                tables.add(tuple(x[i]*read(h, *y)
                                 for x, y in product((E, F), (E, F, common))))
                slices.add(tuple(common[i]*read(h, *y) for y in (E, F, common)))
            self.assertEqual((len(tables), len(slices)), (6, 3))

    def test_unit_mean_exchange(self):
        selected = set()
        for t in SAMPLES:
            h = seed(t)
            a, b, c = map(matrix, orbit(h))
            square = matmul(a, a) == scale(THREE, IDENTITY)
            self.assertEqual(square, partner(h) == negate(h) and perpendicular(h))
            self.assertEqual(square, add(matmul(a, b), matmul(b, a)) == BLANK)
            self.assertEqual(square, matmul(a, b) == scale(V+(-U), c))
            if square:
                selected.add(t)
                self.assertEqual(matmul(matmul(a, b), c), scale(THREE*(V+(-U)), IDENTITY))
        self.assertEqual(selected, {Q, -Q})

    def test_metric_of_complementary_gap(self):
        gap = ((U+(-V), ZERO), (ZERO, V+(-U)))
        target = matmul(adjoint(gap), gap)
        for i, k in product((ZERO, ONE, Q, -Q, U*Q, V*Q), repeat=2):
            h = i, ONE, k
            a = matrix(h)
            gram = matmul(adjoint(a), a)
            self.assertEqual(gram[0][1] == ZERO, partner(h) == negate(h))
            self.assertEqual(all(gram[j][j] == target[j][j] for j in (0, 1)), perpendicular(h))
            self.assertEqual(gram == target, partner(h) == negate(h) and perpendicular(h))
        for t in SAMPLES:
            a = matrix(seed(t))
            probes = (E, (ONE, ONE))
            agrees = all(length2(apply(a, x)) == length2(apply(gap, x)) for x in probes)
            self.assertEqual(agrees, matmul(a, a) == target)

    def test_without_exchange(self):
        phase = THIRD*(ONE+Scalar(4)*Q)
        self.assertEqual(phase*phase.star(), ONE)
        for h, both in (((ONE, ONE, -HALF), False), ((Q*phase, ONE, Q*phase.star()), True)):
            self.assertNotIn(h, orbit(seed(Q))+orbit(seed(-Q)))
            self.assertNotEqual(h, h[::-1])
            a, b, c = map(matrix, orbit(h))
            self.assertEqual(matmul(a, a), scale(THREE, IDENTITY))
            self.assertEqual(matmul(a, b), scale(V+(-U), c))
            self.assertEqual(adjoint(a) == a, both)
            self.assertEqual(perpendicular(h), both)

    def test_without_unit_mean(self):
        # Exchange and partner symmetry survive in both examples.
        p = HALF*(U+(-V))
        for h, square in (((p, ZERO, p), True), ((TWO*Q, TWO, TWO*Q), False)):
            self.assertEqual(h, h[::-1])
            self.assertEqual(partner(h), negate(h))
            a, b, _ = map(matrix, orbit(h))
            self.assertEqual(matmul(a, a) == scale(THREE, IDENTITY), square)
            self.assertEqual(add(matmul(a, b), matmul(b, a)) == BLANK, not square)


class AuditTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
        check.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_locked_input(self):
        self.assertEqual(check.PUBLIC, check.NS + "particle_area_return")
        self.assertEqual(check.MODEL, check.NS + "particle_area_model")
        self.assertEqual(self.args[check.PUBLIC], self.args[check.lock.ANCHOR])
        self.assertEqual(self.args[check.MODEL], [])
        extra = {**self.args, check.PUBLIC: [*self.args[check.PUBLIC], "prescribed cancellation"]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            check.lock.validate(self.data, extra, [check.PUBLIC])

    def test_host_dependency(self):
        n, bad = check.NS + "particle_area_compare", "Classical.choice"
        self.assertNotIn(bad, self.data)
        data = {**self.data, n: list(self.data[n]), bad: [bad, "axiom", "", []]}
        data[n][3] = [*data[n][3], bad]
        with self.assertRaisesRegex(ValueError, "Additional host declarations"):
            check.lock.no_new_foundation(data, [check.PUBLIC])

    def test_missing_dependencies(self):
        for start, lost in (("read", "area_right"),
                            ("sum", "particle_area_balance"),
                            ("scale", "particle_area_square"),
                            ("neighbor", "particle_tripod_neighbor"),
                            ("select", "particle_area_root"),
                            ("frame", "particle_tripod_joint"),
                            ("distinguish", "particle_metric_separation"),
                            ("model", "particle_area_return")):
            with self.subTest(start=start, lost=lost):
                n = check.NS + "particle_area_" + start
                matches = [v for v in self.data[n][3] if v.rsplit(".", 1)[-1] == lost]
                self.assertEqual(len(matches), 1)
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [v for v in data[n][3] if v != matches[0]]
                with self.assertRaisesRegex(ValueError, "Missing dependency"):
                    check.selection(data)

    def test_imported_conclusion(self):
        for start, target in (("AreaOutput", "ColumnPair"),
                              ("AreaOutput", "PlaneFit"),
                              ("particle_area_sum", "particle_area_scale"),
                              ("particle_area_compare", "particle_tripod_phase"),
                              ("particle_area_neighbor", "particle_tripod_orthogonal")):
            with self.subTest(component=start, injected=target):
                n, bad = check.NS + start, check.NS + target
                self.assertIn(bad, self.data)
                self.assertNotIn(bad, check.lock.closure(self.data, n))
                data = {**self.data, n: list(self.data[n])}
                data[n][3] = [*data[n][3], bad]
                with self.assertRaises(ValueError):
                    check.selection(data)


if __name__ == "__main__":
    unittest.main()
