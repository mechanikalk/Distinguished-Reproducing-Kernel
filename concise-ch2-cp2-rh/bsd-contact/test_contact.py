"""Mutation controls for the proof ledger and separate rational coordinate checks."""
from fractions import Fraction as Q
import gzip
import json
from math import isqrt
import unittest
import sys

import check_contact as contact
from check_contact import BRANCH, NS, points

# Both BSD packages contain a test_readings module. Use the point examples.
sys.path.insert(0, str(points.HERE))
from test_readings import POINTS, SIGNED, trace


def roots(x):
    if x < 0:
        return set()
    y = Q(isqrt(x.numerator), isqrt(x.denominator))
    return {y, -y} if y*y == x else set()


def sources(z):
    """Read the two square conditions, retaining both signs at each step."""
    for u in roots(z+2) - {Q(0)}:
        for b in roots(trace(z)):
            for l in roots(2*(z-1+b)):
                m = l-u
                x = (m*m-z)/2
                yield x, (x+2)*l, m


class Coordinates(unittest.TestCase):
    def test_unit_and_anchor(self):
        self.assertEqual(roots(trace(Q(2))), {Q(2), Q(-2)})
        self.assertEqual({2*(1+b) for b in roots(trace(Q(2)))}, {Q(6), Q(-2)})
        for z in (Q(2), Q(1), Q(-2)):
            self.assertEqual(list(sources(z)), [])
        self.assertEqual({(x,y) for x,y,_ in sources(Q(-7,4))},
                         {(1,3),(1,-3),(2,4),(2,-4)})

    def test_restore_every_contact(self):
        for x, y in SIGNED:
            m = 3*x*x/(2*y)
            z = m*m - 2*x
            self.assertIn((x, y, m), set(sources(z)))

    def test_recovered_points(self):
        tested = set()
        for z in {z for z,_ in POINTS} | {Q(a,b) for b in range(1, 21) for a in range(-60, 61)}:
            for x, y, m in sources(z):
                self.assertEqual(y*y, x**3+8)
                self.assertEqual(2*m*y, 3*x*x)
                self.assertEqual(m*m, 2*x + z)
                self.assertEqual((y+m*(z-x))**2, z**3+8)
                tested.add(z)
        self.assertIn(Q(-7,4), tested)


class Evidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.raw = gzip.decompress((contact.SAVED / "kernel.json.gz").read_bytes())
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
                         json.loads((contact.SAVED / "summary.json").read_text()))
        self.assertEqual(self.args[contact.ENTRY], self.args[points.lock.ANCHOR])
        self.assertEqual(self.args[contact.MODEL], [])

    def test_source_is_derived(self):
        self.args[contact.ENTRY].append(["premise", True, "Exists", ["Exists"]])
        self.rejected("Changed input")

    def test_source_smuggled_into_square(self):
        self.data[NS + "BCSecond"][3].append(NS + "BPContact")
        self.rejected("Dependent measurements")

    def test_forget_second_reading(self):
        self.data[contact.RESULT][3].remove(NS + "BCSecond")
        self.rejected("Missing statement component")

    def test_use_necessity_for_sufficiency(self):
        self.data[NS + "bc_recover"][3].append(NS + "bc_necessary")
        self.rejected("Dependent measurements")

    def test_changed_point_result(self):
        self.data[NS + "bp_result"][2] += " changed"
        self.rejected("Changed inherited declaration")


if __name__ == "__main__":
    unittest.main()
