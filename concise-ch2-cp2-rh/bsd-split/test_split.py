"""Exact coordinates and negative controls. These supply no inputs to Lean."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
import gzip
import json
import unittest

import check_split as audit
from check_split import BRANCH, NS, points
from test_contact import POINTS, SIGNED, roots, sources, trace


def multiply(left, right):
    u, v = left
    r, s = right
    return u*r - 3*v*s, u*s + v*r


def square(value):
    """Test squares by their rational coefficients, including the zero cases."""
    x, y = value
    for r in roots(x*x + 3*y*y):
        for p in roots((r+x)/2):
            for q in roots((r-x)/6):
                if multiply((p, q), (p, q)) == value:
                    return True
    return False


def factor(x, sign):
    return x-1, Q(sign)


def agree(x, y, sign):
    return square(multiply(factor(x, sign), factor(y, sign)))


def contact(z):
    for x, y, m in sources(z):
        if y*y == x**3+8 and 2*m*y == 3*x*x and z == m*m-2*x:
            return True
    return False


class Readings(unittest.TestCase):
    def test_norm_and_recovery(self):
        for x, _ in POINTS:
            self.assertEqual(multiply(factor(x, 1), factor(x, -1)), (trace(x), 0))
            for sign in (1, -1):
                self.assertEqual(square(factor(x, sign)), contact(x))
        self.assertTrue(roots(trace(Q(2))))
        self.assertFalse(square(factor(Q(2), 1)))
        for u, v in product(map(Q, range(-4, 5)), repeat=2):
            self.assertTrue(square(multiply((u, v), (u, v))))

    def line(self, x, u, y, m):
        d = u-m*(x+2)
        z = m*m-x-y
        self.assertEqual((m*(z+2)+d)**2, z**3+8)
        for sign in (1, -1):
            val = (3*m+d, -sign*m)
            self.assertNotEqual(val, (0, 0))
            pair = multiply(factor(x, sign), factor(y, sign))
            self.assertEqual(multiply(pair, factor(z, sign)), multiply(val, val))
            for r, s, t in ((x,y,z), (y,z,x), (x,z,y)):
                self.assertEqual(agree(r, s, sign), contact(t))

    def test_secants_and_verticals(self):
        for (x, u), (y, v) in combinations(POINTS, 2):
            if x == y:
                self.assertTrue(agree(x, y, 1) and agree(x, y, -1))
            else:
                self.line(x, u, y, (u-v)/(x-y))

    def test_repeated_intersections(self):
        for x, u in SIGNED:
            self.line(x, u, x, 3*x*x/(2*u))
        x, u = Q(1), Q(3)
        visited = set()
        for _ in range(5):
            m = 3*x*x/(2*u)
            self.line(x, u, x, m)
            z = m*m-2*x
            self.assertNotIn(z, visited)
            self.assertTrue(contact(z))
            visited.add(z)
            x, u = z, u+m*(z-x)
        for r, s in combinations(visited, 2):
            self.assertTrue(agree(r, s, 1) and agree(r, s, -1))

    def test_four_and_signs(self):
        reps = (Q(-2), Q(1), Q(2), Q(-7,4))
        xs = {x for x, _ in POINTS}
        self.assertTrue(set(reps) <= xs)
        for sign in (1, -1):
            for x, y in combinations(reps, 2):
                self.assertFalse(agree(x, y, sign))
            for x, y in product(xs, repeat=2):
                self.assertEqual(agree(x, y, sign), agree(y, x, -sign))
                if contact(x):
                    self.assertEqual(agree(x, y, sign), contact(y))
            for x, y, z in product(xs, repeat=3):
                if agree(x, y, sign) and agree(y, z, sign):
                    self.assertTrue(agree(x, z, sign))

    def test_count_step(self):
        # Test both uses of the same count calculation in EXHAUSTION.md.
        for u in {Q(i, j) for i in range(1, 160) for j in range(1, 90)}:
            for h, c in ((-6, 12), (12, -12)):
                if not roots(u+h+c/u):
                    continue
                a, b = u.numerator, u.denominator
                H = a*a+h*a*b+c*b*b
                g = gcd(a*b, H)
                self.assertEqual(12 % g, 0)
                self.assertTrue(roots(Q(a*b, g)))
                choices = (1, 3) if c == 12 else (1, 6)
                self.assertTrue(any(roots(u/d) for d in choices))

    def test_candidate_exclusions(self):
        # Substitute the candidate into m²w² without assuming m exists.
        for w in {Q(i, j) for i in range(1, 30) for j in range(1, 23)}:
            z = w*w
            self.assertEqual((2*z*z-6*z+6)+z*z, 3*((z-1)**2+1))
            self.assertEqual((2*z*z+12*z-6)+(z-3)**2, 3*(z+1)**2)
            self.assertEqual((3*z*z+12*z-4)+4, 3*(z*z+4*z))

    def test_four_class_prediction(self):
        sample = set(POINTS)
        for _ in range(4):
            for (x, u), (y, v) in product(sample, repeat=2):
                if x == y and (u != v or u == 0):
                    continue
                m = (v-u)/(y-x) if x != y else 3*x*x/(2*u)
                z = m*m-x-y
                sample.add((z, u+m*(z-x)))
        xs = {x for x, _ in sample}
        reps = (Q(-2), Q(1), Q(2), Q(-7,4))
        self.assertGreater(len(xs), 90)
        for x in xs:
            self.assertTrue(roots(x**3+8))
            if x == -2:
                continue
            r = x+2
            linked = not roots(r)
            if linked:
                self.assertTrue(roots(r/3))
                r = 12/r
            self.assertTrue(roots(r))
            b = r-3
            R = 2*(b+max(roots(b*b+3)))
            self.assertGreater(R, 0)
            self.assertEqual(R+12-12/R, 4*r)
            neutral = bool(roots(R))
            self.assertEqual(neutral, not roots(R/6))
            expected = (Q(-2) if linked else Q(-7,4)) if neutral else (Q(1) if linked else Q(2))
            for sign in (1, -1):
                row = (R/2, Q(sign))
                self.assertEqual(multiply(row, row), (R*b, sign*R))
                self.assertEqual([p for p in reps if agree(x, p, sign)], [expected])


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        cls.kinds = points.declarations(points.files(pkg=BRANCH), BRANCH)

    def setUp(self):
        self.kernel = json.loads(self.raw)
        self.data = {row[0]: row for row in self.kernel[0]}
        self.args = {row[0]: row[1] for row in self.kernel[1]}

    def rejected(self, error):
        with self.assertRaisesRegex(ValueError, error):
            points.inspect_kernel(self.kernel, self.kinds, BRANCH)

    def test_full(self):
        self.assertEqual(points.inventory(self.raw, BRANCH),
                         json.loads((audit.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[audit.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[audit.MODEL], [])

    def test_extra_hypothesis(self):
        self.args[audit.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_factor_assumes_contact(self):
        self.data[NS + "BSAgree"][3].append(NS + "BPFromContact")
        self.rejected("Dependent measurements")

    def test_incidence_assumes_square(self):
        self.data[NS + "BSRelated"][3].append(NS + "BSSquare")
        self.rejected("Dependent measurements")

    def test_recovery_uses_necessity(self):
        self.data[NS + "bs_recover"][3].append(NS + "bs_necessary")
        self.rejected("Dependent measurements")

    def test_missing_comparison(self):
        self.data[NS + "BSVisible"][3].remove(NS + "BSAgree")
        self.rejected("Missing statement component")

    def test_changed_point_supplier(self):
        self.data[NS + "bp_result"][2] += " changed"
        self.rejected("Changed inherited declaration")

    def test_changed_spectral_supplier(self):
        self.data[NS + "bi_split"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
