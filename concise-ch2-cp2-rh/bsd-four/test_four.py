"""Independent rational checks, plus negative controls on the proof inventory."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd
import gzip
import json
import unittest

import check_four as audit
from check_four import BRANCH, NS, points
from test_split import POINTS, agree, contact, roots, trace


def expand():
    sample = set(POINTS)
    for _ in range(2):
        for (x, u), (y, v) in product(sample, repeat=2):
            if x == y and (u != v or u == 0):
                continue
            m = (v-u)/(y-x) if x != y else 3*x*x/(2*u)
            z = m*m-x-y
            sample.add((z, u+m*(z-x)))
    return sample


def related(p, q):
    x, u = p
    y, v = q
    return x == y or contact(((v-u)/(y-x))**2-x-y)


ANCHOR = (Q(-2), Q(0))


def bits(p):
    """Only incidence and rational trace. No signed factor test."""
    return bool(roots(trace(p[0]))), contact(p[0]) or related(p, ANCHOR)


class Coordinates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sample = expand()

    def test_table(self):
        anchors = {(False, True): ANCHOR, (True, False): (Q(2), Q(4)),
                   (False, False): (Q(1), Q(3)), (True, True): (Q(-7,4), Q(13,8))}
        self.assertTrue(set(anchors.values()) <= self.sample)
        for p in self.sample:
            self.assertEqual(p[1]**2, p[0]**3+8)
            self.assertEqual([key for key, q in anchors.items() if related(p,q)], [bits(p)])
            self.assertEqual(contact(p[0]), bits(p) == (True, True))

    def test_all_pairs(self):
        signatures = {p: bits(p) for p in self.sample}
        for p, q in combinations_with_replacement(self.sample, 2):
            same = signatures[p] == signatures[q]
            self.assertEqual(related(p, q), same)
            self.assertEqual(agree(p[0], q[0], 1), same)
            self.assertEqual(agree(p[0], q[0], -1), same)

    def test_exchange(self):
        for x, y in self.sample - {ANCHOR}:
            m = y/(x+2)
            z = m*m+2-x
            v = m*(z+2)
            self.assertEqual(v*v, z**3+8)
            self.assertEqual((x+2)*(z+2), 12)
            self.assertNotEqual(bool(roots(x+2)), bool(roots(z+2)))
            first, second = bits((x,y))
            self.assertEqual(bits((z,v)), (not first, second))
            self.assertFalse(related((x,y), (z,v)))

    def test_pair_after_forgetting_square(self):
        for p in self.sample:
            x, y = p
            if x == -2:
                partner = Q(-7,4), Q(13,8)
            else:
                m = y/(x+2)
                z = m*m+2-x
                partner = z, m*(z+2)
            for q in self.sample:
                self.assertEqual(bits(p)[1] == bits(q)[1], related(p,q) or related(partner,q))

    def check_counts(self, r, slope, h, k):
        self.assertGreater(r, 0)
        self.assertEqual(r+h+k/r, slope*slope)
        a, b = r.numerator, r.denominator
        p, d = abs(slope.numerator), slope.denominator
        H = a*a+h*a*b+k*b*b
        g, rem = divmod(a*b,d*d)
        self.assertEqual(rem, 0)
        self.assertEqual(H, g*p*p)
        self.assertEqual(gcd(g,b), 1)
        self.assertEqual(12 % g, 0)
        self.assertEqual(r, g*Q(d,b)**2)
        return g//4 if g % 4 == 0 else g

    def test_both_uses_of_twelve(self):
        first, second = set(), set()
        for x, y in self.sample - {ANCHOR}:
            r = x+2
            first.add(self.check_counts(r, y/r, -6, 12))
            if not roots(r):
                continue
            b = x-1
            B = max(roots(trace(x)))
            R = 2*(b+B)
            self.assertEqual(R*2*(B-b), 12)
            second.add(self.check_counts(R, 2*max(roots(r)), 12, -12))
        self.assertEqual(first, {1,3})
        self.assertEqual(second, {1,6})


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

    def test_incidence_assumes_trace(self):
        self.data[NS + "BFEven"][3].append(NS + "BPTrace")
        self.rejected("Dependent measurements")

    def test_trace_square_assumes_incidence(self):
        self.data[NS + "BPSquare"][3].append(NS + "BFEven")
        self.rejected("Dependent measurements")

    def test_comparison_assumes_incidence(self):
        self.data[NS + "BSAgree"][3].append(NS + "BFEven")
        self.rejected("Dependent measurements")

    def test_common_count_assumes_descent(self):
        self.data[NS + "bf_count"][3].append(NS + "bf_norm_descent")
        self.rejected("Dependent measurements")

    def test_no_upper_bound(self):
        self.data[NS + "BFExact"][3].remove(NS + "BFCover")
        self.rejected("Missing statement component")

    def test_missing_examples(self):
        self.data[NS + "BFExact"][3].remove(NS + "BFPatterns")
        self.rejected("Missing statement component")

    def test_missing_signs(self):
        self.data[audit.RESULT][3].remove(NS + "BISplit")
        self.rejected("Missing statement component")

    def test_missing_pair_comparison(self):
        self.data[audit.RESULT][3].remove(NS + "BFOrbit")
        self.rejected("Missing statement component")

    def test_changed_supplier(self):
        self.data[NS + "bs_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
