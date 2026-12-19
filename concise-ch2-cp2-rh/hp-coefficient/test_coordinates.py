"""Exact controls for the finite two-shift calculation. No output feeds Lean."""
from fractions import Fraction
from functools import reduce
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
import unittest


spec = spec_from_file_location(
    "_variation_coordinates", Path(__file__).resolve().parents[1] / "hp-variation/test_coordinates.py")
ref = module_from_spec(spec)
spec.loader.exec_module(ref)


def columns(word, z, s):
    """HVDelta uses the old positions as sources before either position updates."""
    u, h, v, g = 1, 0, 0, 1
    U = H = V = G = 0
    for a, b in word:
        n = a*a + b*b
        H, G = H + u + s*U, G + v + s*V
        U, V = n*U + H, n*V + G
        h, g = h + z*u, g + z*v
        u, v = n*u + h, n*v + g
    return (u, h, v, g), (U, H, V, G)


def words():
    for size in range(1, 5):
        yield from product(ref.PRIMES, repeat=size)


class CoefficientCoordinates(unittest.TestCase):
    def test_two_shifts_and_diagonal(self):
        shifts = (-14, -7, -6, -3, -1, 0, 1, Fraction(2, 3))
        for word in [(), *words()]:
            coeff = ref.trace_coefficients(word) if word else (2,)
            for z, s in product(shifts, repeat=2):
                base, delta = columns(word, z, s)
                self.assertEqual(base, columns(word, z, z)[0])
                self.assertEqual(tuple(x + (s-z)*d for x, d in zip(base, delta)),
                                 columns(word, s, s)[0])
                self.assertEqual(base[0] + base[3], sum(a*z**i for i, a in enumerate(coeff)))
                # Divided differences of monomials also work when s = z.
                expected = sum(a * sum(s**k * z**(i-1-k) for k in range(i))
                               for i, a in enumerate(coeff))
                self.assertEqual(delta[0] + delta[3], expected)

    def test_mixed_area_and_both_returns(self):
        counts = [0, 0, 0]
        for word in words():
            q = reduce(ref.mul, word)
            for z in range(-18, 1):
                (u, h, v, g), (U, H, V, G) = columns(word, z, z)
                trace, slope = u + g, U + G
                self.assertEqual(u*g - v*h, q[0]**2 + q[1]**2)
                self.assertEqual(U*g - v*H, V*h - u*G)
                inputs, y, j = ref.drive(word, z, q, trace)
                self.assertEqual((y, j), (ref.ZERO, (-q[0], q[1])))
                self.assertEqual(inputs[len(word)], (v, 0))
                mass = sum(a*a + b*b for a, b in inputs)
                self.assertEqual(slope*v - trace*V, mass)
                self.assertGreater(mass, 0)
                counts[0] += 1
                counts[1] += trace == 0
                counts[2] += v == 0
                for jump in (slope, slope + 1):
                    trial, dy, dj = ref.drive(word, z, ref.ZERO, jump, inputs)
                    self.assertEqual(trial[len(word)], (V, 0))
                    self.assertEqual(ref.mul(q, dy), ((slope-jump)*v, 0))
                    self.assertEqual(ref.mul(q, dj), ((slope-jump)*g, 0))
                    self.assertEqual((dy, dj) == (ref.ZERO, ref.ZERO), jump == slope)
        self.assertEqual(counts, [2280, 12, 51])

    def test_orientation_and_lost_readings(self):
        word = (ref.PRIMES[0],) * 2
        # At the blank midpoint only the outgoing reading sees the error.
        # At this zero of the trace only the final position sees it.
        for z, trace, slope, blank in ((-3, -4, 0, True), (-1, 0, 4, False)):
            (u, h, v, g), (U, H, V, G) = columns(word, z, z)
            self.assertEqual((u + g, U + G, v == 0), (trace, slope, blank))
            self.assertNotEqual(U*g - v*H, u*G - V*h)
            inputs, _, _ = ref.drive(word, z, (0, 2), trace)
            _, dy, dj = ref.drive(word, z, ref.ZERO, slope + 1, inputs)
            self.assertEqual((dy == ref.ZERO, dj == ref.ZERO), (blank, not blank))

    def test_weights_on_repeated_orders(self):
        # Diagnostic for the next comparison. Compute both slot masses
        # independently from the returned trial and the edge discrepancy.
        roots = 0
        returns = 0
        for word in words():
            coeff = ref.trace_coefficients(word)
            for z in range(-18, 0):
                if sum(a*z**i for i, a in enumerate(coeff)):
                    continue
                roots += 1
                first = None
                for repeat in range(1, 10):
                    order = word * repeat
                    q = reduce(ref.mul, order)
                    (u, _, v, g), (U, _, _, G) = columns(order, z, z)
                    self.assertEqual(u + g == 0, repeat % 2 == 1)
                    if u + g:
                        continue
                    returns += 1
                    phi, end, _ = ref.drive(order, z, q, 0)
                    self.assertEqual(end, ref.ZERO)
                    self.assertEqual(phi[len(order)], (v, 0))
                    position = sum(a*a + b*b for a, b in phi)
                    response = 0
                    for (a, b), x, (r, s) in zip(order + order, phi, phi[1:] + [end], strict=True):
                        y, j = ref.mul((a, -b), x)
                        response += (r-y)**2 + (s-j)**2
                    # The second slot has the weight 1/h and h^2 = -z.
                    second = Fraction(response, -z)
                    self.assertEqual(second, position)
                    weight = Fraction(v*v, position + second)
                    self.assertGreater(weight, 0)
                    self.assertEqual(weight, Fraction(v, 2*(U + G)))
                    self.assertNotEqual(weight, Fraction(v, U + G))
                    if repeat == 1:
                        first = weight
                    self.assertEqual(repeat * weight, first)
                    if len(word) == 1:
                        self.assertEqual(weight, Fraction(1, 2*repeat))
        self.assertEqual((roots, returns), (12, 60))

    def test_same_endpoint_different_orders(self):
        a, b, c = ref.PRIMES
        for word, at_zero, at_root in (((a, b, c, b), (651, 814), (0, 107)),
                                       ((a, b, b, c), (651, 790), (168, 83))):
            self.assertEqual(reduce(ref.mul, word), (11, 23))
            for z, expected in ((0, at_zero), (-7, at_root)):
                self.assertEqual(tuple(col[0] + col[3] for col in columns(word, z, z)), expected)


if __name__ == "__main__":
    unittest.main()
