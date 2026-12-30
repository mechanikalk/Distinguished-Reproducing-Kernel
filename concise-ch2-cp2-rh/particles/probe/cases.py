"""Exact controls for the two-input probe. These examples supply no Lean data."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import unittest


# Both packages have a cases.py. Load the upstream controls under a distinct name.
spec = spec_from_file_location("covariance_cases",
                               Path(__file__).resolve().parents[1] / "covariance" / "cases.py")
cv = module_from_spec(spec)
spec.loader.exec_module(cv)
from test_mean import ONE, THIRD, TWO, ZERO, inverse, read
from test_mixing import AXES, BLANK, slices


A, B = cv.IDENTITY
AA, AB, BB = AXES
THREE = ONE + TWO
ANY, NONE = "every scalar", "no scalar"
VALUES = -THIRD, TWO*THIRD


def probe(row, reference, r, s):
    """Quadratic coefficients of C and its two-image sum, for one linear row."""
    factors = reference, row
    c = cv.linear_product(*factors)
    u, v = (cv.linear_product(*cv.matmul(factors, m)) for m in (r, s))
    return c, tuple(i+j for i, j in zip(u, v))


def ratio(rows, reference, r, s):
    """Solve every coefficient equation for a single scalar without a candidate list."""
    result = ANY
    for row in rows:
        c, total = probe(row, reference, r, s)
        for base, target in zip(cv.multiply(THREE, c), total):
            if base == ZERO:
                if target != ZERO:
                    return NONE
                continue
            if result == ANY:
                result = target*inverse(base)
            if result*base != target:
                return NONE
    return result


def diagonal(d, e):
    """Cubic coefficients of A(x)D(x) + B(x)E(x)."""
    return d[0], d[1]+e[0], d[2]+e[1], e[2]


class ProbeTests(unittest.TestCase):
    def test_two_image_sum_and_candidate_equalities(self):
        for a, b in cv.ORIENTATIONS:
            r, s = cv.diagonal(a, b), cv.diagonal(b, a)
            examples = (BLANK, AA, AB, BB, *cv.orbit_for(a, b, cv.PHASE))
            for d, e in product(examples, repeat=2):
                # Each y monomial supplies a linear row in x. One scalar
                # must work for all three, even if some rows vanish.
                for u, v in zip(d, e):
                    c, total = probe((u, v), A, r, s)
                    self.assertEqual(c, (u, v, ZERO))
                    self.assertEqual(total, (-u, TWO*v, ZERO))
                q = ratio(zip(d, e), A, r, s)
                self.assertEqual(q in (ANY, VALUES[0]), e == BLANK)
                self.assertEqual(q in (ANY, VALUES[1]), d == BLANK)
                self.assertEqual(q == ANY, d == e == BLANK)
                self.assertEqual(q == NONE, d != BLANK and e != BLANK)

    def test_pointwise_ratios_need_not_agree(self):
        d, e = (ONE, -ONE, ZERO), (ZERO, -ONE, ONE)
        for a, b in cv.ORIENTATIONS:
            r, s = cv.diagonal(a, b), cv.diagonal(b, a)
            rows = [(read(d, *y), read(e, *y)) for y in (A, B, (ONE, ONE), (ONE, -ONE))]
            self.assertEqual([ratio([row], A, r, s) for row in rows], [*VALUES, ANY, NONE])
            self.assertEqual(ratio(rows[:3], A, r, s), NONE)
            self.assertEqual(ratio(zip(d, e), A, r, s), NONE)

    def test_identical_diagonals_and_blank_difference(self):
        left, right = (AB, BLANK), (BLANK, AA)
        difference = AB, cv.multiply(-ONE, AA)
        self.assertEqual(diagonal(*left), diagonal(*right))
        self.assertEqual(diagonal(*difference), (ZERO,)*4)
        # At y=(1,1) the first two slices are A and B, hence distinct.
        rows = [tuple(read(h, ONE, ONE) for h in table) for table in (left, right, difference)]
        self.assertEqual(rows[:2], [A, B])
        for a, b in cv.ORIENTATIONS:
            r, s = cv.diagonal(a, b), cv.diagonal(b, a)
            self.assertEqual(tuple(ratio(zip(*p), A, r, s) for p in (left, right)), VALUES)
            self.assertEqual(ratio(zip(*difference), A, r, s), NONE)
            c, total = probe(rows[2], A, r, s)
            self.assertEqual((read(c, ONE, ONE), read(total, ONE, ONE)), (ZERO, -THREE))

    def test_complementary_diagonals_recover_all_six_coordinates(self):
        for a, b in cv.ORIENTATIONS:
            examples = (BLANK, AA, AB, BB, *cv.orbit_for(a, b, cv.PHASE))
            for d, e in product(examples, repeat=2):
                r = diagonal(cv.multiply(a, d), cv.multiply(b, e))
                s = diagonal(cv.multiply(b, d), cv.multiply(a, e))
                full = tuple(u+v for u, v in zip(r, s))
                self.assertEqual(full, diagonal(d, e))
                first = tuple((u+(-b)*v)*inverse(a+(-b)) for u, v in zip(r, full))
                second = tuple(v+(-u) for u, v in zip(first, full))
                self.assertEqual(first, (*d, ZERO))
                self.assertEqual(second, (ZERO, *e))
            # Even a single shifted diagonal loses information.
            self.assertEqual(diagonal(cv.multiply(a, cv.multiply(b, AB)), BLANK),
                             diagonal(BLANK, cv.multiply(b, cv.multiply(a, AA))))

    def test_fixed_and_moved_reference(self):
        for a, b in cv.ORIENTATIONS:
            orbit = cv.orbit_for(a, b, cv.PHASE)
            r, s = cv.diagonal(a, b), cv.diagonal(b, a)
            charge = cv.diagonal(*VALUES)
            counts = Counter()
            for t in cv.frames(orbit):
                rt, st = cv.conjugate(t, r), cv.conjugate(t, s)
                # Pull back both arguments at all three positions. Each
                # nonzero second factor must give the same two outcomes.
                fixed = tuple(ratio([row], A, r, s) for row in t)
                for pair in cv.tables(orbit, t):
                    tables = tuple(map(slices, pair))
                    self.assertEqual(tuple(ratio(zip(*p), A, r, s) for p in tables), fixed)
                    moved = tuple(ratio(zip(*p), t[0], rt, st) for p in tables)
                    self.assertEqual(moved, VALUES)
                counts[fixed] += 1
                (u, v), (w, z) = t
                self.assertEqual(fixed == VALUES, v == w == ZERO)
                self.assertEqual(fixed == VALUES[::-1], u == z == ZERO)
                self.assertEqual(fixed == (NONE, NONE), ZERO not in (u, v, w, z))
                self.assertEqual(fixed == VALUES, cv.matmul(t, charge) == cv.matmul(charge, t))
                self.assertEqual(fixed == VALUES, rt == r)
            self.assertEqual(counts, {VALUES: 64, VALUES[::-1]: 64, (NONE, NONE): 14})


if __name__ == "__main__":
    unittest.main()
