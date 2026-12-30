"""Exact finite tests of signed weights and midpoint projections. No data enter Lean."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import reduce
import unittest


@dataclass(frozen=True)
class Real:
    """Rational coordinates a + b sqrt(37) for the unequal-prime example."""
    a: F
    b: F = F(0)

    def __add__(self, other):
        if not isinstance(other, Real):
            other = Real(other)
        return Real(self.a + other.a, self.b + other.b)

    __radd__ = __add__

    def __neg__(self):
        return Real(-self.a, -self.b)

    def __mul__(self, other):
        if not isinstance(other, Real):
            other = Real(other)
        return Real(self.a*other.a + 37*self.b*other.b, self.a*other.b + self.b*other.a)

    __rmul__ = __mul__

    def inverse(self):
        den = self.a*self.a - 37*self.b*self.b
        return Real(F(self.a, den), F(-self.b, den))


ZERO = (Real(0), Real(0))
UNIT = (Real(1), Real(0))
P, Q = (1, 1), (2, 1)


def star(x):
    return x[0], -x[1]


def mul(x, y):
    a, b = x
    c, d = y
    return a*c + -(b*d), a*d + b*c


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(c, x):
    return c*x[0], c*x[1]


def pair(x, y):
    return reduce(add, (mul(a, star(b)) for a, b in zip(x, y, strict=True)), ZERO)


def forward(edges, x):
    return [add(b, scale(-1, mul(star(p), a)))
            for p, a, b in zip(edges, x, x[1:] + [ZERO], strict=True)]


def reverse(edges, y):
    # The first and final positions are fixed at zero.
    return [ZERO] + [add(y[i-1], scale(-1, mul(edges[i], y[i]))) for i in range(1, len(y))]


def mass(x):
    return pair(x, x)[0]


class SignedWeights(unittest.TestCase):
    def returned(self, word, square):
        endpoint = reduce(mul, word, UNIT)
        x, j = ZERO, endpoint
        table, response = [], []
        for p in word * 2:
            table.append(x)
            rhs = add(j, scale(-square, x))
            j = scale(F(1, p[0]**2 + p[1]**2), mul(star(p), rhs))
            response.append(j)
            x = add(mul(star(p), x), j)
        self.assertEqual((x, j), (ZERO, scale(-1, star(endpoint))))
        self.assertEqual(forward(word * 2, table), response)
        return table

    def lifts(self, word, square):
        """Store the state (x, sqrt(square) y) by its two coefficient tables."""
        edges = word * 2
        x = self.returned(word, square)
        dx = forward(edges, x)
        lifts = []
        for sign in (1, -1):
            y = [scale(sign * square.inverse(), a) for a in dx]
            # T(x, sqrt(square) y) = sign sqrt(square) (x, sqrt(square) y).
            self.assertEqual(reverse(edges, y), [scale(sign, a) for a in x])
            self.assertEqual(dx, [scale(sign * square, a) for a in y])
            self.assertEqual(mass(x), square * mass(y))
            self.assertNotEqual(mass(x), Real(0))
            lifts.append((x, y))
        self.assertEqual(add(pair(x, x), scale(square, pair(lifts[0][1], lifts[1][1]))), ZERO)
        return lifts

    def projection(self, square, state):
        """Project the midpoint unit onto one signed state in both slots."""
        x, y = state
        total = mass(x) + square * mass(y)
        c = scale(total.inverse(), star(x[len(x)//2]))
        return [mul(c, a) for a in x], [mul(c, a) for a in y]

    def test_unit_sign_pair_and_complex_rescaling(self):
        for p in (P, Q, (3, -2), (3, 0)):
            square = Real(1 + p[0]**2 + p[1]**2)
            outputs = []
            for state in self.lifts((p,), square):
                proj = self.projection(square, state)
                self.assertEqual(proj[0][1], (Real(F(1, 2)), Real(0)))
                for c in ((0, -1), (2, 3), (F(-1, 3), F(2, 5))):
                    scaled = tuple([mul(c, a) for a in slot] for slot in state)
                    self.assertEqual(self.projection(square, scaled), proj)
                outputs.append(proj)
            for slot, target in enumerate(([ZERO, UNIT], [ZERO, ZERO])):
                self.assertEqual(list(map(add, outputs[0][slot], outputs[1][slot])), target)

    def test_prime_power_reduction(self):
        for p in (P, Q):
            square = Real(1 + p[0]**2 + p[1]**2)
            for length in (1, 3, 5, 7, 11):
                for state in self.lifts((p,) * length, square):
                    weight = self.projection(square, state)[0][length][0]
                    self.assertEqual(length * weight, Real(F(1, 2)))
                    x, y = state
                    mid = mass([x[length]])
                    self.assertEqual(mid * mass(x).inverse(), 2 * weight)
                    self.assertNotEqual(mid * (mass(x) + mass(forward((p,) * (2*length), x))).inverse(),
                                        weight)

    def test_seventh_power_missing_mass(self):
        # Polynomial coefficients in x = z + 3, in ascending degree.
        # v advances by the same recurrence, starting at zero and one.
        def next_row(prev, now):
            return [u - 2*v for u, v in zip([0] + now, prev + [0, 0], strict=True)]

        trace, midpoint = [[2], [0, 1]], [[0], [1, 0]]
        for _ in range(6):
            for rows in (trace, midpoint):
                rows.append(next_row(rows[-2], rows[-1]))
        cubic = [-7, 14, -7, 1]
        factor = [0]*8
        for i, c in enumerate(cubic):
            factor[2*i+1] = c * 2**(3-i)
        self.assertEqual(trace[7], factor)
        self.assertEqual((midpoint[7][0], trace[7][1]), (-8, -56))
        for n in (-7, -1, 1, 7):
            self.assertNotEqual(sum(c*n**i for i, c in enumerate(cubic)), 0)

        square = Real(3)
        lifts = self.lifts((P,) * 7, square)
        parts = [self.projection(square, state) for state in lifts]
        total = list(map(add, parts[0][0], parts[1][0]))
        self.assertEqual(list(map(add, parts[0][1], parts[1][1])), [ZERO]*14)
        self.assertEqual(mass(total), Real(F(1, 7)))
        probe = [ZERO]*7 + [UNIT] + [ZERO]*6
        rest = [add(a, scale(-1, b)) for a, b in zip(probe, total, strict=True)]
        self.assertEqual(mass(rest), Real(F(6, 7)))
        self.assertEqual(pair(total, rest), ZERO)
        for x, _ in lifts:
            self.assertEqual(x[7], (Real(-8), Real(0)))
            self.assertEqual(pair(x, rest), ZERO)

    def test_unequal_primes_resolve_the_midpoint(self):
        # The two orders have the same trace z^2 + 9z + 11. At its two
        # zeros the four signed projections should recover the unit test.
        squares = [Real(F(9, 2), F(sign, 2)) for sign in (-1, 1)]
        weights = []
        for word in ((P, Q), (Q, P)):
            states = [self.lifts(word, a) for a in squares]
            for x, y in states[0]:
                for u, v in states[1]:
                    self.assertEqual(pair(x, u), ZERO)
                    self.assertEqual(pair(y, v), ZERO)
            midpoint = [ZERO, ZERO, UNIT, ZERO]
            projected = []
            for a, lifts in zip(squares, states, strict=True):
                self.assertEqual(a*a + 11, 9*a)
                low, high = [self.projection(a, state) for state in lifts]
                slope = 9 + (-2)*a
                for proj in (low, high):
                    self.assertEqual(scale(2*slope, proj[0][2]), lifts[0][0][2])
                self.assertEqual(list(map(add, low[1], high[1])), [ZERO]*4)
                projected.append(list(map(add, low[0], high[0])))
            weights.append([row[2][0] for row in projected])
            # Resolve successive squared actions at every position.
            actual = midpoint
            for _ in range(6):
                self.assertEqual(list(map(add, *projected)), actual)
                actual = reverse(word*2, forward(word*2, actual))
                projected = [[scale(a, x) for x in row]
                             for a, row in zip(squares, projected, strict=True)]
        self.assertEqual(sum(weights[0]), Real(1))
        self.assertEqual(weights[0], [Real(F(1, 2), F(sign*3, 74)) for sign in (1, -1)])
        self.assertEqual(weights[0], weights[1][::-1])


if __name__ == "__main__":
    unittest.main()
