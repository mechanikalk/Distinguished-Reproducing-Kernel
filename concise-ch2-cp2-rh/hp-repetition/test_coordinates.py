"""Exact rational checks on repeated prime steps. No root samples or Lean inputs."""
from fractions import Fraction as F
from itertools import zip_longest
import unittest


# Polynomial coefficients in ascending order. Keep zero as a single entry.
ZERO, ONE, X = (0,), (1,), (0, 1)


def add(a, b):
    terms = [x + y for x, y in zip_longest(a, b, fillvalue=0)]
    while len(terms) > 1 and not terms[-1]:
        terms.pop()
    return tuple(terms)


def scale(k, a):
    return tuple(k*x for x in a) if k else ZERO


def mul(a, b):
    terms = [0]*(len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            terms[i+j] += x*y
    return add(terms, ZERO)


def derivative(a):
    return tuple(i*x for i, x in enumerate(a) if i) or ZERO


def walk(norms, z=X, wrong_source=False):
    """Multiply the old and changed columns, independently of differentiation."""
    u, h, v, g = ONE, ZERO, ZERO, ONE
    U = H = V = G = ZERO
    for n in norms:
        a, b = (h, g) if wrong_source else (u, v)
        H, G = add(add(H, a), mul(z, U)), add(add(G, b), mul(z, V))
        U, V = add(scale(n, U), H), add(scale(n, V), G)
        h, g = add(h, mul(z, u)), add(g, mul(z, v))
        u, v = add(scale(n, u), h), add(scale(n, v), g)
    return add(u, g), v, add(U, G)


def remainder(a, modulus):
    """Remainder at a monic polynomial, including reducible ones."""
    while len(a) >= len(modulus):
        offset = len(a) - len(modulus)
        a = add(a, (0,)*offset + scale(-a[-1], modulus))
    return a


class Repetition(unittest.TestCase):
    def test_all_shifts(self):
        # Polynomial equality checks each shift, including z=0 and v=0.
        for n in (2, 5, 9, 13, 17, 29, 37, 49):
            for length in range(1, 22):
                with self.subTest(n=n, length=length):
                    trace, v, t = walk([n]*length)
                    self.assertEqual(t, derivative(trace))
                    self.assertEqual(t, scale(length, v))
                    self.assertEqual(trace[0], 1 + n**length)
                    self.assertEqual(t[0], length * sum(n**k for k in range(length)))
        self.assertEqual(walk([2, 2], (-3,)), ((-4,), ZERO, ZERO))

    def test_seven_simultaneous_returns(self):
        # Work in Q[x]/(trace), where x=z+3. No factor is discarded.
        z = (-3, 1)
        trace, v, t = walk([2]*7, z)
        self.assertEqual(trace, (0, -56, 0, 56, 0, -14, 0, 1))
        self.assertEqual(t, derivative(trace))
        # Seven disjoint sign changes put all roots strictly below x=3.
        cuts = (-3, F(-5, 2), -2, -1, 1, 2, F(5, 2), 3)
        values = [sum(a*r**i for i, a in enumerate(trace)) for r in cuts]
        self.assertTrue(all(a*b < 0 for a, b in zip(values, values[1:])))

        def product(*args):
            r = ONE
            for a in args:
                r = remainder(mul(r, a), trace)
            return r

        # Clear the complex phase with p=1+i. At position k the true
        # table is p^(7-k) times the displayed polynomial. Each response
        # is at the next position and has that position's scale.
        positions, responses = [ZERO, ONE], []
        for k in range(14):
            if k:
                positions.append(add(product(X, positions[k]), scale(-2, positions[k-1])))
            responses.append(add(positions[k+1], scale(-2, positions[k])))
        self.assertEqual(positions[7], v)
        self.assertEqual(positions[-1], ZERO)
        self.assertEqual(responses[-1], (-128,))

        def pairing(a, b, start=0):
            total = ZERO
            for k, (r, s) in enumerate(zip(a, b, strict=True), start):
                total = add(total, scale(F(2)**(7-k), product(r, s)))
            return total

        phi = positions[:-1]
        mass = pairing(phi, phi)
        self.assertEqual(mass, product(t, v))
        self.assertEqual(pairing(responses, responses, 1), product((3, -1), mass))
        # Verify inverses in the entire quotient. In particular t is a
        # unit, so all seven roots are simple. Neither signed slot is lost.
        inverse = scale(F(1, 7*512), (8, 0, -1))
        self.assertEqual(product(mass, inverse), ONE)
        c = product(v, inverse)
        self.assertEqual(product(t, c), ONE)
        self.assertEqual(scale(F(1, 2), product(v, c)), (F(1, 14),))
        component = [product(c, row) for row in phi]
        unit = [ZERO]*7 + [ONE] + [ZERO]*6
        rest = [add(n, scale(-1, d)) for n, d in zip(unit, component, strict=True)]
        self.assertEqual(pairing(component, rest), ZERO)
        self.assertEqual(pairing(rest, rest), (F(6, 7),))

        # The trace of multiplication in the square-free quotient sums
        # all seven evaluations. This tests every position of the unit.
        def total(row):
            diagonal = 0
            for i in range(7):
                column = product((0,)*i + row)
                if len(column) > i:
                    diagonal += column[i]
            return diagonal

        self.assertEqual([total(row) for row in component], [u[0] for u in unit])
        # Remove the rational root x=0. The other six together supply
        # the residual, without choosing a representative of any root.
        missing = [(total(row) - row[0],) for row in component]
        self.assertEqual(missing, [(row[0],) for row in rest])
        self.assertEqual(pairing(missing, missing), (F(6, 7),))

    def test_mixed_norms_and_changed_rules(self):
        for a, b in ((2, 5), (5, 2), (9, 13), (13, 9)):
            trace, v, t = walk([a, b])
            self.assertEqual(t, derivative(trace))
            self.assertEqual(add(t, scale(-2, v)), (a - b,))
        trace, v, t = walk([2]*7)
        changed_trace, _, bad = walk([2]*7, wrong_source=True)
        self.assertEqual(changed_trace, trace)
        self.assertNotEqual(bad, t)
        # Subtracting v is the wrong trace in the identity basis.
        self.assertNotEqual(derivative(add(trace, scale(-1, v))), t)


if __name__ == "__main__":
    unittest.main()
