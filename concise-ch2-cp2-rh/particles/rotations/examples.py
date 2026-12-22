"""Exact second-input comparisons. These tests supply no data to Lean."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "mixing"))
from test_mixing import BLANK, PHASES, combine, orbit_for, slices
from test_shared import ZERO, diagonal, motions, pair, tables
from test_mean import (
    HALF, IDENTITY, ONE, ORIENTATIONS, PHASE, Q, TWO, add, adjoint, gram, matmul,
    matrix, multiply, pull, scale,
)
from test_turns import wedge


CYCLES = ((0, 1, 2), (1, 2, 0), (2, 0, 1))


def second_images(orbit, motion, factor=ONE):
    """Recover all six table coefficients for each row at each position.

    The first variable is linear. Its two slices are quadratics determined
    by their values at e, f and e+f. The same motion acts only on y.
    """
    images = []
    for h in orbit:
        left, right = pair(h, second=motion)
        a, b = slices(multiply(factor, left))
        c, d = slices(multiply(factor, right))
        if b != BLANK or c != BLANK or a != d:
            raise AssertionError("The two first readings were changed or saw different images")
        images.append(a)
    return tuple(images)


def signed_orders(orbit):
    for order, signs in product(permutations(range(3)), product((ONE, -ONE), repeat=3)):
        yield order, signs, tuple(multiply(s, orbit[k]) for k, s in zip(order, signs))


def generated(maps, rotation):
    # R³ = -Id. Check closure rather than assuming these words suffice.
    return {matmul(scale(s, axis), turn)
            for axis, s, turn in product((*maps, IDENTITY), (ONE, -ONE),
                                         (IDENTITY, rotation, matmul(rotation, rotation)))}


class RotationTests(unittest.TestCase):
    def test_axes_and_cycle_on_both_rows(self):
        for (a, b), phase in product(ORIENTATIONS, PHASES):
            orbit = orbit_for(a, b, phase)
            maps = tuple(map(matrix, orbit))
            r = diagonal(a, b)
            self.assertEqual(gram(r), IDENTITY)
            self.assertEqual(wedge(*r), ONE)
            self.assertEqual(second_images(orbit, r), orbit[1:] + orbit[:1])
            self.assertEqual(matmul(r, matmul(r, r)), scale(-ONE, IDENTITY))
            for k, (u, v, w) in enumerate(zip(maps, maps[1:]+maps[:1], maps[2:]+maps[:2])):
                self.assertEqual(gram(u), IDENTITY)
                self.assertEqual(wedge(*u), ONE)
                self.assertEqual(matmul(u, u), scale(-ONE, IDENTITY))
                self.assertEqual(matmul(u, v), w)
                self.assertEqual(matmul(v, u), scale(-ONE, w))
                signed = tuple(h if k == j else multiply(-ONE, h) for j, h in enumerate(orbit))
                self.assertEqual(second_images(orbit, u), signed)
                # The two minus signs commute on graphs, but a change of
                # position and a change of signs need not commute.
                self.assertEqual(second_images(orbit, matmul(u, v)),
                                 second_images(orbit, matmul(v, u)))
                self.assertNotEqual(second_images(orbit, matmul(u, r)),
                                    second_images(orbit, matmul(r, u)))
                self.assertNotEqual(tables(orbit, u), tables(signed))

    def test_motion_criteria_and_two_lifts(self):
        for a, b in ORIENTATIONS:
            orbit = orbit_for(a, b, PHASE)
            r = diagonal(a, b)
            seen = {}
            cases = set()
            for v in motions(orbit):
                self.assertEqual(gram(v), IDENTITY)
                image = second_images(orbit, v)
                u, w, t = map(matrix, image)
                area = wedge(*v) == ONE
                axes = v[0][1] == v[1][0] == ZERO
                closes = matmul(u, w) == t
                same = tuple(pull(h, a, b) for h in image) == image[1:] + image[:1]
                self.assertEqual(closes, area)
                self.assertEqual(same, axes)
                self.assertEqual(closes and same, axes and v[0][0]*v[1][1] == ONE)
                cases.add((same, closes))
                other = seen.setdefault(image, v)
                self.assertIn(v, (other, scale(-ONE, other)))
                self.assertEqual(image, second_images(orbit, scale(-ONE, v)))
                # Probe a separate question about transporting the cycle as well.
                moved_r = matmul(adjoint(v), matmul(r, v))
                self.assertEqual(second_images(image, moved_r), image[1:] + image[:1])
            self.assertEqual(cases, set(product((True, False), repeat=2)))

    def test_one_axis_extracts_all_three_coefficients(self):
        for a, b in ORIENTATIONS:
            orbit = orbit_for(a, b, PHASE)
            u = matrix(orbit[0])
            for weights in product((ZERO, ONE, Q, a), repeat=3):
                section = combine(orbit, weights)
                for _ in range(3):
                    moved = second_images((section,), u)[0]
                    picked = tuple(HALF*(x+y) for x, y in zip(section, moved))
                    self.assertEqual(picked, multiply(weights[0], orbit[0]))
                    section = pull(section, a, b)
                    weights = (weights[2], weights[0], weights[1])

    def test_product_and_fixed_cycle(self):
        for (a, b), phase in product(ORIENTATIONS, (ONE, PHASE)):
            orbit = orbit_for(a, b, phase)
            hits = Counter()
            for order, signs, image in signed_orders(orbit):
                u, v, w = map(matrix, image)
                closes = matmul(u, v) == w
                cyclic = order in CYCLES
                self.assertEqual(closes, (signs[0]*signs[1]*signs[2] == ONE) == cyclic)
                if closes:
                    forward = tuple(pull(h, a, b) for h in image) == image[1:] + image[:1]
                    backward = tuple(pull(h, b, a) for h in image) == image[1:] + image[:1]
                    self.assertEqual(forward, cyclic and signs == (ONE,)*3)
                    self.assertEqual(backward, not cyclic and signs == (-ONE,)*3)
                    hits[cyclic, forward, backward] += 1
            self.assertEqual(hits, {(True, True, False): 3, (True, False, False): 9,
                                    (False, False, True): 3, (False, False, False): 9})

    def test_generated_motions_and_signed_images(self):
        for (a, b), phase in product(ORIENTATIONS, (ONE, PHASE)):
            orbit = orbit_for(a, b, phase)
            maps = tuple(map(matrix, orbit))
            r = diagonal(a, b)
            group = generated(maps, r)
            self.assertEqual(len(group), 24)
            for generator in (*maps, r):
                self.assertEqual({matmul(generator, m) for m in group}, group)
            images = Counter(second_images(orbit, m) for m in group)
            expected = {h for order, (x, y, z), h in signed_orders(orbit)
                        if order in CYCLES and x*y*z == ONE}
            self.assertEqual(len(expected), 12)
            self.assertEqual(images, {h: 2 for h in expected})

    def test_reversed_products(self):
        for (a, b), phase in product(ORIENTATIONS, (ONE, PHASE)):
            orbit = orbit_for(a, b, phase)
            maps = tuple(map(matrix, orbit))
            u, v, _ = maps
            # Test the identities for (U+V)/sqrt(2) after clearing
            # denominators. No real square root is used in this field.
            c = add(u, v)
            self.assertEqual(gram(c), scale(TWO, IDENTITY))
            self.assertEqual(wedge(*c), TWO)
            self.assertEqual(second_images(orbit, c, HALF),
                             (orbit[1], orbit[0], multiply(-ONE, orbit[2])))
            group = generated(maps, diagonal(a, b))
            reverse = {second_images(orbit, matmul(c, m), HALF) for m in group}
            expected = {h for order, (x, y, z), h in signed_orders(orbit)
                        if order not in CYCLES and x*y*z == -ONE}
            self.assertEqual(len(expected), 12)
            self.assertEqual(reverse, expected)
            # The available skew scalar Q has the same norm but Q² = -1/2.
            # Both rows now see a reversal with the wrong product.
            skew = scale(Q, c)
            self.assertEqual(gram(skew), IDENTITY)
            self.assertEqual(wedge(*skew), -ONE)
            f, g, h = map(matrix, second_images(orbit, skew))
            self.assertEqual(matmul(f, g), scale(-ONE, h))
            self.assertNotEqual(matmul(f, g), h)


if __name__ == "__main__":
    unittest.main()
