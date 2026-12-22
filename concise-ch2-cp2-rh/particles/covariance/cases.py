"""Exact transport controls on a finite set of motions. No proof data for Lean."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rotations"))
from examples import (
    HALF, IDENTITY, ONE, ORIENTATIONS, PHASE, TWO, ZERO, add, adjoint, combine,
    diagonal, generated, gram, matmul, matrix, motions, multiply, orbit_for, pair,
    scale, second_images, tables, wedge,
)


def conjugate(t, r):
    return matmul(adjoint(t), matmul(r, t))


def frames(orbit):
    # Include oblique frames with determinant one and with other phases.
    return motions(orbit) | {
        matmul(matrix(h), diagonal(phase, ONE))
        for h, phase in product(orbit, (PHASE, -ONE))
    }


def linear_product(f, g):
    return f[0]*g[0], f[0]*g[1] + f[1]*g[0], f[1]*g[1]


class CovarianceTests(unittest.TestCase):
    def test_cycle_and_complement(self):
        three = scale(ONE + TWO, IDENTITY)
        for a, b in ORIENTATIONS:
            orbit = orbit_for(a, b, PHASE)
            for t in frames(orbit):
                self.assertEqual(gram(t), IDENTITY)
                r = conjugate(t, diagonal(a, b))
                s = conjugate(t, diagonal(b, a))
                self.assertEqual(gram(r), IDENTITY)
                self.assertEqual(gram(s), IDENTITY)
                self.assertEqual(add(r, s), IDENTITY)
                self.assertEqual(matmul(r, s), IDENTITY)
                self.assertEqual(matmul(s, r), IDENTITY)
                image = second_images(orbit, t)
                self.assertEqual(second_images(image, r), image[1:] + image[:1])
                self.assertEqual(second_images(image, s), image[2:] + image[:2])
                # Both signs cycle the same graphs. For the negative sign,
                # the only possible complement has Gram matrix 3 Id.
                opposite = scale(-ONE, r)
                self.assertEqual(gram(opposite), IDENTITY)
                self.assertEqual(second_images(image, opposite), image[1:] + image[:1])
                other = add(IDENTITY, r)
                self.assertEqual(add(opposite, other), IDENTITY)
                self.assertEqual(gram(other), three)
                self.assertNotEqual(gram(other), IDENTITY)

    def test_first_readings_and_fixed_reference(self):
        for a, b in ORIENTATIONS:
            orbit = orbit_for(a, b, PHASE)
            base = diagonal(a, b)
            outcomes = set()
            for t in frames(orbit):
                r = conjugate(t, base)
                s = conjugate(t, diagonal(b, a))
                f, g = t
                self.assertEqual(matmul(t, r), (multiply(a, f), multiply(b, g)))
                self.assertEqual(matmul(t, s), (multiply(b, f), multiply(a, g)))
                fixed = t[0][1] == t[1][0] == ZERO
                self.assertEqual(r == base, fixed)
                self.assertEqual(matmul(t, base) == matmul(t, r), fixed)
                self.assertEqual(r == diagonal(b, a), t[0][0] == t[1][1] == ZERO)
                outcomes.add((fixed, wedge(*t) == ONE))
            self.assertEqual(outcomes, set(product((True, False), repeat=2)))

    def test_sign_of_the_frame(self):
        for (a, b), phase in product(ORIENTATIONS, (ONE, PHASE)):
            orbit = orbit_for(a, b, phase)
            for t in generated(tuple(map(matrix, orbit)), diagonal(a, b)):
                negative = scale(-ONE, t)
                self.assertEqual(conjugate(t, diagonal(a, b)), conjugate(negative, diagonal(a, b)))
                self.assertEqual(second_images(orbit, t), second_images(orbit, negative))
                self.assertEqual(linear_product(*t), linear_product(*negative))
                for f, g in zip(t, negative):
                    self.assertNotEqual(f, g)
                    self.assertEqual(linear_product(f, f), linear_product(g, g))
                # Exact two-input tables retain the first factor's sign.
                for h, moved, opposite in zip(orbit, tables(orbit, t), tables(orbit, negative)):
                    self.assertEqual(pair(h, second=t), pair(h, second=negative))
                    for row, other in zip(moved, opposite):
                        self.assertEqual(row, multiply(-ONE, other))
                        self.assertNotEqual(row, other)

    def test_recover_motion_from_area_sum(self):
        for a, b in ORIENTATIONS:
            orbit = orbit_for(a, b, PHASE)
            for t in frames(orbit):
                image = second_images(orbit, t)
                total = combine(image, (ONE, ONE, ONE))
                self.assertEqual(total, multiply(b + (-a), linear_product(*t)))
                u, v, w = map(matrix, image)
                area_sum = add(add(u, v), w)
                self.assertEqual(area_sum, matrix(total))
                r = conjugate(t, diagonal(a, b))
                s = conjugate(t, diagonal(b, a))
                d = wedge(*t)
                self.assertEqual(area_sum, scale(d, add(s, scale(-ONE, r))))
                recovered = scale(HALF, add(IDENTITY, scale(-ONE, area_sum)))
                self.assertEqual(recovered == r, d == ONE)
                self.assertEqual(recovered == r, matmul(u, v) == w)


if __name__ == "__main__":
    unittest.main()
