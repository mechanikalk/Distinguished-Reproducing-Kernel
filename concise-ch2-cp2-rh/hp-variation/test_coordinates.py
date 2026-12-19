"""Exact finite controls for the first variation. No output feeds Lean."""
from fractions import Fraction
from functools import reduce
from itertools import product
import unittest


ZERO = (0, 0)
PRIMES = ((1, 1), (2, 1), (3, -2))


def mul(x, y):
    a, b = x
    c, d = y
    return a*c - b*d, a*d + b*c


def drive(word, z, initial, jump, source=None):
    """Run two copies in Gaussian rational coordinates, retaining every input."""
    x, h, inputs = ZERO, initial, []
    for i, (a, b) in enumerate(word + word):
        if i == len(word):
            re, im = jump if isinstance(jump, tuple) else (jump, 0)
            h = h[0] - re, h[1] - im
        inputs.append(x)
        u, v = ZERO if source is None else source[i]
        # p j = h + z x + U, then y = p* x + j.
        r, s = mul((a, -b), (h[0] + z*x[0] + u, h[1] + z*x[1] + v))
        n = a*a + b*b
        h = Fraction(r, n), Fraction(s, n)
        r, s = mul((a, -b), x)
        x = r + h[0], s + h[1]
    return inputs, x, h


def read_jump(word, z, initial, source=None):
    """Solve the affine boundary equations from two trials at one shift."""
    def residual(c):
        _, y, j = drive(word, z, initial, c, source)
        return y + (j[0] + initial[0], j[1] - initial[1])

    values = {Fraction(a, a-b) for a, b in zip(residual(0), residual(1)) if a != b}
    value, = values
    return value


def trace_coefficients(word):
    """Expand the trace as closed paths through [[n+z, 1], [z, 1]]."""
    result = [0] * (len(word) + 1)
    for path in product((0, 1), repeat=len(word)):
        coeff = [1]
        for (a, b), src, dst in zip(word, path, path[1:] + path[:1], strict=True):
            if src == 0:
                base = a*a + b*b if dst == 0 else 0
                coeff = [base*x + y for x, y in zip(coeff + [0], [0] + coeff)]
        for i, value in enumerate(coeff):
            result[i] += value
    return result


class Coordinates(unittest.TestCase):
    def test_variation_against_trace_coefficients(self):
        counts = [0, 0, 0]
        for length in range(1, 5):
            for word in product(PRIMES, repeat=length):
                q = reduce(mul, word)
                coeff = trace_coefficients(word)
                for z in range(-18, 1):
                    trace = read_jump(word, z, q)
                    inputs, y, j = drive(word, z, q, trace)
                    slope = read_jump(word, z, ZERO, inputs)
                    self.assertEqual(trace, sum(a*z**i for i, a in enumerate(coeff)))
                    self.assertEqual(slope, sum(i*a*z**(i-1) for i, a in enumerate(coeff[1:], 1)))
                    self.assertEqual((y, j), (ZERO, (-q[0], q[1])))
                    v, im = inputs[length]
                    self.assertEqual(im, 0)
                    mass = sum(a*a + b*b for a, b in inputs)
                    self.assertGreater(mass, 0)
                    counts[0] += trace != 0
                    counts[1] += trace == 0
                    counts[2] += v == 0
                    for c in (slope, slope + 1, slope - 1):
                        varied, dy, dj = drive(word, z, ZERO, c, inputs)
                        dv, im = varied[length]
                        self.assertEqual(im, 0)
                        self.assertEqual((dy, dj) == (ZERO, ZERO), c == slope)
                        self.assertEqual(dy == ZERO, c*v - trace*dv == mass)
                        self.assertEqual(slope*v - trace*dv, mass)
                        if trace == 0:
                            self.assertNotEqual(slope, 0)
                            self.assertEqual(c*v == mass, c == slope)
        self.assertEqual(counts, [2268, 12, 51])

    def test_sources_and_cuts(self):
        for length in range(1, 5):
            for word in product(PRIMES, repeat=length):
                q = reduce(mul, word)
                coeff = trace_coefficients(word)
                for z in range(-18, 1):
                    if sum(a*z**i for i, a in enumerate(coeff)):
                        continue
                    inputs, _, _ = drive(word, z, q, 0)
                    v = inputs[length][0]
                    self.assertNotEqual(v, 0)
                    # Pair a complex source at a single position, then
                    # subtract its component at the live midpoint.
                    for i, (a, b) in enumerate(inputs):
                        source = [ZERO] * (2*length)
                        source[i] = (2, 3)
                        pair = mul(source[i], (a, -b))
                        jump = tuple(t / v for t in pair)
                        self.assertEqual(drive(word, z, ZERO, jump, source)[1], ZERO)
                        self.assertEqual(drive(word, z, ZERO, 0, source)[1] == ZERO, pair == ZERO)
                        x, y = source[length]
                        source[length] = x - jump[0], y - jump[1]
                        self.assertEqual(drive(word, z, ZERO, 0, source)[1], ZERO)
                    # Mark the same cell on both traversals.
                    for i in range(length):
                        cut = word[i:] + word[:i]
                        t = drive(cut, z, q, 0)[0][length][0]
                        source = [ZERO] * (2*length)
                        source[i], source[i+length] = inputs[i], inputs[i+length]
                        mass = sum(a*a + b*b for a, b in source)
                        self.assertEqual(t*v, mass)
                        self.assertEqual(drive(word, z, ZERO, t, source)[1:], (ZERO, ZERO))

    def test_each_final_reading_can_miss_the_jump(self):
        word = (PRIMES[0],) * 2
        self.assertEqual(trace_coefficients(word), [5, 6, 1])
        # The second column is (z+3, z+1), so either row can vanish.
        for z, trace, v, slope in ((-3, -4, 0, 0), (-1, 0, 2, 4)):
            inputs, _, _ = drive(word, z, (0, 2), trace)
            self.assertEqual(inputs[2], (v, 0))
            for c in range(-10, 11):
                _, dy, dj = drive(word, z, ZERO, c, inputs)
                self.assertEqual(dy == ZERO, v == 0 or c == slope)
                self.assertEqual(dj == ZERO, z == -1 or c == slope)

    def test_source_and_jump_sign(self):
        word = PRIMES[:1]
        inputs, _, _ = drive(word, -3, word[0], 0)
        self.assertEqual(inputs, [ZERO, (1, 0)])
        for source, c in ((inputs, 1), (inputs, -1), (None, 1), ([ZERO, (-1, 0)], 1)):
            _, dy, dj = drive(word, -3, ZERO, c, source)
            self.assertEqual((dy, dj) == (ZERO, ZERO), source == inputs and c == 1)


if __name__ == "__main__":
    unittest.main()
