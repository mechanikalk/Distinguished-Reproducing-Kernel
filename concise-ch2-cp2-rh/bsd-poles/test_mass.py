"""Check the finite inequalities in MASS.md on the original coefficient rows."""

from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, gcd, isqrt
from pathlib import Path
from runpy import run_path
import unittest

general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))


def check_mass(A, B, depth, X=96):
    """Use actual cell counts and repeated divisor sums, including at t*d."""
    h = general["omitted"](A, B)
    assert h
    primes = general["PRIMES"]
    c = depth*(depth+1)//2
    bound = 2*(c+1)

    @lru_cache(None)
    def coefficient(n):
        value = 1
        for p in primes:
            if n == 1:
                break
            if n % p:
                continue
            if h % p == 0:
                return 0
            a = p+1-general["count"](A, B, p)
            previous, here = 0, 1
            while n % p == 0:
                previous, here = here, a*here-p*previous
                n //= p
            value *= here
        assert n == 1
        return value

    @lru_cache(None)
    def scan(i, n):
        if i == 0:
            return coefficient(n)
        return sum(scan(i-1, d)+(0 if d*d == n else scan(i-1, n//d))
                   for d in range(1, isqrt(n)+1) if n % d == 0)

    def row(n):
        return scan(depth, n)

    # Test the unconditional case and, if present, a fixed negative multiplier.
    ts = [1]
    first = next((n for n in range(2, 101) if row(n) < 0), None)
    if first:
        ts.append(first)
    visited = squares = composites = paired = 0
    H = sum(Q(1, m) for m in range(1, X+1))
    for t in ts:
        modulus = h*t*factorial(bound)
        allowed = [m for m in range(1, X+1) if gcd(m, modulus) == 1]
        rough = sum(Q(1, m) for m in allowed)
        assert modulus*rough >= H
        chosen = {}
        for u in allowed:
            factors = [p for p in primes if u % p == 0]
            if any(u % (p*p) == 0 for p in factors):
                continue
            d = 1
            loss = Q(0)
            for p in factors:
                assert p > bound
                if row(p):
                    d *= p
                else:
                    assert row(p*p) == c-p
                    d *= p*p
                    squares += 1
                loss += Q(c, p)
            assert u <= d <= u*u and d not in chosen and gcd(d, t) == 1
            assert Q(abs(row(d)), d) >= (1-loss)/u
            chosen[d] = row(d)
            visited += 1
            composites += len(factors) > 1
        mass = sum(Q(abs(a), d) for d, a in chosen.items())
        assert 2*mass >= rough
        # The induction uses a subsequence. Check the finite shell inequality.
        for j in range(1, 4):
            shell = {d: a for d, a in chosen.items() if 16**(j-1) < d <= 16**j}
            assert sum(Q(abs(a), d) for d, a in shell.items()) <= Q(
                16*sum(map(abs, shell.values())), 16**j)
        if t == 1:
            continue
        N = 2*t*X*X
        signed = {d: (N+1-d)*a for d, a in chosen.items()}
        for d, a in chosen.items():
            assert t*d not in signed and row(t*d) == row(t)*a
            signed[t*d] = (N+1-t*d)*row(t*d)
            paired += 1
        for sign in (-1, 1):
            side = sum(max(0, sign*b) for b in signed.values())
            assert side >= (N//2)*sum(map(abs, chosen.values()))
    return visited, squares, composites, paired


class Mass(unittest.TestCase):
    def test_moving_signs(self):
        # The first divisor pass on the recovered prime cube.
        _, G, *_ = general["layers"](0, 8)
        self.assertLess(G[7], 0)
        for m, positive, negative in ((256, 35744, 32618), (512, 180424, 188626)):
            for sign, expected in ((1, positive), (-1, negative)):
                total = sum((m+1-u)*max(0, sign*G[u]) for u in range(1, m+1, 2))
                self.assertEqual(total, expected)
                # Independent evaluation of the selected terms at spacing 16.
                # Even divisors drop out of the original coefficient.
                N = 16*(m+1)-1
                F = general["coefficients"](0, 8)
                selected = 0
                for j in range(16, N+1, 32):
                    value = sum(F[a] for a in range(1, j//16+1, 2) if j % a == 0)
                    selected += (N+1-j)*max(0, sign*value)
                self.assertEqual(selected, 16*total)

    def test_signs(self):
        trials = []
        for A, B in ((0, 8), (-1, 0), (-1, 1), (2, -1), (0, 1), (2, 3)):
            for depth in range(5):
                with self.subTest(A=A, B=B, depth=depth):
                    trial = check_mass(A, B, depth)
                    self.assertGreater(trial[0], 0)
                    trials.append(trial)
        self.assertEqual(tuple(map(sum, zip(*trials))), (1291, 164, 102, 616))


if __name__ == "__main__":
    unittest.main()
