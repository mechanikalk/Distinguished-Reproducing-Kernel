"""Independent exact calculations and negative controls on the Lean proof closure."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import gcd
import gzip
import json
import unittest

import check_lines as audit
from check_lines import NS, points, BRANCH
from test_four import ANCHOR, bits, expand, related, trace
from test_contact import roots, sources


def scale(z, r):
    # Directly subtract r on both diagonal entries of the prime columns.
    return ((2+z-r)*(1-r)-z)/r


def answers(point):
    s, e = bits(point)
    return True, e, s, s == e


class Coordinates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sample = expand()

    def test_all_lines_and_both_outputs(self):
        pairs = set()
        for p, q in combinations_with_replacement(self.sample, 2):
            x, u = p
            y, v = q
            if x == y and (u != v or not u):
                self.assertEqual(answers(p), answers(q))
                continue
            m = 3*x*x/(2*u) if x == y else (v-u)/(y-x)
            z = m*m-x-y
            t = u+m*(z-x)
            self.assertEqual(t*t, z**3+8)
            pairs.add((bits(p), bits(q)))
            pairs.add((bits(q), bits(p)))
            expected = tuple(a == b for a, b in zip(answers(p), answers(q)))
            self.assertEqual(answers((z, t)), expected)
            self.assertEqual(answers((z, -t)), expected)
        self.assertEqual(len(pairs), 16)

    def test_all_predicates_on_classes(self):
        # Exhaust all 16 predicates on the four patterns.
        rows = list(product((False, True), repeat=2))
        allowed = []
        for values in product((False, True), repeat=4):
            test = dict(zip(rows, values))
            if all(test[(a == b, c == d)] == (test[(a,c)] == test[(b,d)])
                   for (a,c),(b,d) in product(rows, repeat=2)):
                allowed.append(test)
        self.assertEqual(len(allowed), 4)
        self.assertEqual(len({(f[bits((Q(1),Q(3)))], f[bits((Q(2),Q(4)))]) for f in allowed}), 4)
        self.assertEqual([f for f in allowed if f[bits(ANCHOR)] and not all(f.values())],
                         [{row: row[1] for row in rows}])

    def test_all_and_anchor(self):
        for p, q in combinations_with_replacement(self.sample, 2):
            self.assertEqual(answers(p) == answers(q), related(p,q))
            self.assertEqual(all(x == y for x,y,keep in zip(answers(p),answers(q),answers(ANCHOR))
                                 if keep), bits(p)[1] == bits(q)[1])

    def test_chord_reaches_every_abscissa(self):
        for x, u in self.sample:
            if x == -2:
                self.assertEqual(1**2-1-2, x)
                continue
            m = u/(x+2)
            z = m*m+2-x
            v = m*(z+2)
            self.assertEqual(v*v, z**3+8)
            self.assertNotEqual(z, -2)
            self.assertEqual((v/(z+2))**2+2-z, x)

    def test_same_shift(self):
        for x, _ in self.sample:
            for r in map(Q, (-3, -1, 1, 2, 3, 4, 5)):
                self.assertEqual(scale(-3, r) - scale((x-1)**2, r), trace(x))
        self.assertFalse(bits(ANCHOR)[0])
        self.assertTrue(bits(ANCHOR)[1])

    def test_multiplier_pairing(self):
        for z, r in product(map(Q, (-3, 0, 1, 7)), map(Q, (-4, -2, -1, 1, 2, 3))):
            for u in (r, 2/r, 4/r, Q(3), Q(-5)):
                self.assertEqual(scale(z,r) == scale(z,u), r == u or r*u == 2)
                if r*u == 4:
                    self.assertEqual(scale(z,r) == scale(z,u), r == u)
        self.assertEqual(scale(Q(-3),Q(1)), 3)
        self.assertEqual(scale(Q(-3),Q(2)), 3)
        self.assertNotEqual(scale(Q(-3),Q(4)), 3)


class Descent(unittest.TestCase):
    """Coordinate diagnostics only for the proposed generation argument."""

    @staticmethod
    def height(s):
        return max(s.numerator, 2*s.denominator)

    def test_tangent_exchange(self):
        for x, y in expand() - {ANCHOR}:
            r, m = x+2, y/(x+2)
            t = 12/r
            h = 3*x*x/(2*y)
            z = h*h-2*x
            self.assertEqual(z+2, (m-h)**2)
            self.assertEqual(2*m*(m-h), t-r)
            self.assertEqual(4*m*m*(z+2), (t-r)**2)
            preimages = set(sources(z))
            self.assertEqual(len(preimages), 4)
            self.assertEqual({u+2 for u,_,_ in preimages}, {r,t})
            self.assertEqual(bool(roots(r)), not roots(t))

    def test_grow_and_reduce(self):
        seen = set()
        for x, y in expand() - {ANCHOR}:
            if y < 0 or not roots(x+2):
                continue
            s = max(roots(x+2))
            a, b = s.numerator, s.denominator
            big = b*b*y/s
            self.assertEqual(big.denominator, 1)
            c = big.numerator
            self.assertEqual(c*c, a**4-6*a*a*b*b+12*b**4)
            self.assertLessEqual(c, self.height(s)**2)
            num, den = abs(a**4-12*b**4), 2*a*b*c
            self.assertEqual(4 % gcd(num, den), 0)
            self.assertGreater(2*max(num, 2*den), self.height(s)**4)
            doubled = Q(num, den)
            self.assertEqual(doubled*doubled, (3*x*x/(2*y))**2-2*x+2)
            self.assertGreater(8*self.height(doubled), self.height(s)**4)
            if self.height(s) < 4:
                self.assertEqual((x,y), (2,4))
                seen.add("base")
                continue
            z = x
            if not bits((x,y))[1]:
                m = (y-4)/(x-2)
                z = m*m-x-2
                self.assertEqual(max(roots(z+2)), Q(2*abs(a*b-c), abs(a*a-4*b*b)))
                self.assertNotEqual(z, 2)
                self.assertEqual(((y+m*(z-x)-4)/(z-2))**2-z-2, x)
                seen.add("chord")
            else:
                seen.add("contact")
            self.assertLessEqual(self.height(max(roots(z+2))), 2*self.height(s)**2)
            smaller = {max(roots(u+2)) for u,_,_ in sources(z) if roots(u+2)}
            self.assertEqual(len(smaller), 1)
            self.assertLess(self.height(smaller.pop()), self.height(s))
        self.assertEqual(seen, {"base", "chord", "contact"})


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

    def test_line_rule_assumes_congruence(self):
        self.data[NS + "BJRule"][3].append(NS + "BJVertical")
        self.rejected("Dependent measurements")

    def test_line_rule_assumes_squares(self):
        self.data[NS + "BJThird"][3].append(NS + "BPSquare")
        self.rejected("Dependent measurements")

    def test_all_uses_sign(self):
        self.data[NS + "BJAll"][3].append(NS + "BSAgree")
        self.rejected("Dependent measurements")

    def test_anchor_rule_uses_conclusion(self):
        self.data[NS + "BJAtAnchor"][3].append(NS + "BFEven")
        self.rejected("Dependent measurements")

    def test_scale_assumes_trace(self):
        self.data[NS + "BJScale"][3].append(NS + "HVAt")
        self.rejected("Dependent measurements")

    def test_difference_assumes_probe(self):
        self.data[NS + "BJChange"][3].append(NS + "BPTrace")
        self.rejected("Dependent measurements")

    def test_missing_reach(self):
        self.data[audit.RESULT][3].remove(NS + "BJReach")
        self.rejected("Missing statement component")

    def test_missing_choice(self):
        self.data[audit.RESULT][3].remove(NS + "BJChoice")
        self.rejected("Missing statement component")

    def test_missing_universal_test(self):
        self.data[NS + "BJVisible"][3].remove(NS + "BJAtAnchor")
        self.rejected("Missing statement component")

    def test_missing_mirror(self):
        self.data[audit.RESULT][3].remove(NS + "BJMirror")
        self.rejected("Missing statement component")

    def test_missing_second_order(self):
        self.data[audit.RESULT][3].remove(NS + "BIOrderTwo")
        self.rejected("Missing statement component")

    def test_changed_supplier(self):
        self.data[NS + "bf_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
