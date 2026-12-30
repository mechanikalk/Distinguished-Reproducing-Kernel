"""Exact weighted tables for two common signed lines. No data enter Lean."""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import unittest


spec = spec_from_file_location("scale", Path(__file__).resolve().parents[1]
                              / "hp-scale" / "test_coordinates.py")
scale = module_from_spec(spec)
spec.loader.exec_module(scale)
walk = scale.common.walk
Term, pair = scale.Term, scale.pair
ZERO, ONE, I = scale.ZERO, scale.ONE, scale.I
ROOT = Term(1, 0, 3)
FIRST = (scale.X, scale.Y)
SECOND = (scale.Y, -1*I*scale.X)
PHASES = tuple(product((ONE, I), (ONE, -1*I)))


def step(u):
    # Apply the discrepancy and its adjoint to the combined table.
    moved = walk.action(u)
    return (Term(moved[0]),) + moved[1:]


def gram(columns):
    return tuple(pair(x, y) for x in columns for y in columns)


class Family:
    def __init__(self, a):
        self.a = a
        self.lines = tuple(scale.Line(a, sign) for sign in (1, -1))
        self.parts = tuple(line.at(line.mass) for line in self.lines)

    def build(self, values):
        u, v = (line.at(x) for line, x in zip(self.lines, values, strict=True))
        return tuple(x+y for x, y in zip(u, v, strict=True))

    def recover(self, u):
        # Use the two projected unit tests after adding the columns.
        return tuple(pair(u, p) for p in self.parts)

    def send(self, u, target, phases=(ONE, ONE)):
        ratio = scale.gain(self.a, target.a)
        return target.build(tuple(ratio*p*x for p, x in
                                  zip(phases, self.recover(u), strict=True)))


class FamilyTransfer(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.sites = {a: Family(a) for a in scale.COUNTS}

    def test_action_and_mixed_readings_on_sums(self):
        for a, source in self.sites.items():
            u, v = source.build(FIRST), source.build(SECOND)
            self.assertNotEqual(pair(u, v), ZERO)
            for x, y in (FIRST, SECOND, (ONE, -1*ONE), (ONE, ZERO), (ZERO, ZERO)):
                z = source.build((x, y))
                self.assertEqual(source.recover(z), (x, y))
                self.assertEqual(pair(z, source.lines[0].n), x+y)
                self.assertEqual(step(z), source.build((ROOT*x, -1*ROOT*y)))
                self.assertEqual(pair(step(z), v), pair(z, step(v)))
                self.assertEqual(pair(z, v), 2*a*(x*SECOND[0].star() + y*SECOND[1].star()))

    def test_independent_phases_and_successive_steps(self):
        for left, right in product(self.sites.values(), repeat=2):
            for phases in PHASES:
                with self.subTest(a=left.a, b=right.a, phases=phases):
                    old = [left.build(x) for x in (FIRST, SECOND)]
                    new = [left.send(u, right, phases) for u in old]
                    self.assertEqual(gram(old), gram(new))
                    gain = scale.gain(left.a, right.a)
                    self.assertEqual(right.recover(new[0]),
                                     (phases[0]*gain*FIRST[0], phases[1]*gain*FIRST[1]))
                    inverse = tuple(p.star() for p in phases)
                    self.assertEqual([right.send(u, left, inverse) for u in new], old)
                    for _ in range(4):
                        old, new = list(map(step, old)), list(map(step, new))
                        self.assertEqual([left.send(u, right, phases) for u in old], new)

    def test_first_into_seventh(self):
        first, seventh = self.sites[1], self.sites[7]
        old = walk.orbit(walk.midpoint(1), 3)
        self.assertEqual(walk.rank(old[:2]), 2)
        self.assertEqual(walk.rank(old), 2)
        n = walk.midpoint(7)
        x = walk.trial(7, 3)
        rest = walk.cut(n, [x, walk.action(x)])
        projected = walk.add(n, -1, rest)
        # The positive transfer carries N and TN to sqrt(7) times
        # the joint projection and its successor.
        block = walk.orbit(projected, 2)
        for u, v in zip(old[:2], block, strict=True):
            image = first.send(tuple(map(Term, u)), seventh)
            self.assertEqual(image, tuple(Term(1, 0, 7)*t for t in v))
        remainder = walk.orbit(rest, 13)
        whole = walk.orbit(n, 15)
        self.assertEqual(walk.rank(block), 2)
        self.assertEqual(walk.rank(remainder[:12]), 12)
        self.assertEqual(walk.rank(remainder), 12)
        self.assertEqual(walk.rank(block + remainder), 14)
        self.assertEqual(walk.rank(whole[:14]), 14)
        self.assertEqual(walk.rank(whole + block + remainder), 14)
        self.assertEqual(walk.pair(rest, rest), F(6, 7))
        for phases in PHASES:
            for u in old[:2]:
                image = first.send(tuple(map(Term, u)), seventh, phases)
                for v in remainder:
                    self.assertEqual(pair(image, tuple(map(Term, v))), ZERO)

    def test_rotation_preserves_gram_but_fails_one_step(self):
        first, seventh = self.sites[1], self.sites[7]

        def rotated(u):
            x, y = first.recover(u)
            c = F(1, 5)*scale.gain(1, 7)
            return seventh.build((c*(3*x - 4*y), c*(4*x + 3*y)))

        old = [first.build(x) for x in (FIRST, SECOND)]
        self.assertEqual(gram(old), gram(list(map(rotated, old))))
        for u in old:
            self.assertEqual(rotated(step(step(u))), step(step(rotated(u))))
            self.assertNotEqual(rotated(step(u)), step(rotated(u)))


if __name__ == "__main__":
    unittest.main()
