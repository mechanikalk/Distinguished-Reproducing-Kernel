"""Exact finite checks for omitted primes. No finite scan tests eventual decay."""

from math import gcd, prod
from pathlib import Path
from runpy import run_path
import unittest


affine = run_path(str(Path(__file__).resolve().parents[1] / "bsd-affine" / "readings.py"))
curve = affine["curve"]
total, spaced, divisors = (affine[name] for name in ("total", "spaced", "divisors"))
MODELS = (*curve["SAMPLES"], (0, 8), (0, 217**3))


def stride(f, p):
    return [f[i//p] if i % p == 0 else 0 for i in range(len(f))]


def column(f, p, a):
    return [x - a*y + p*z for x, y, z in zip(f, stride(f, p), stride(f, p*p))]


def omit(f, mask):
    return [x if gcd(n, mask) == 1 else 0 for n, x in enumerate(f)]


class Readings(unittest.TestCase):
    def test_column_pass_and_totals(self):
        for model in MODELS:
            h = curve["omitted"](*model)
            base = curve["coefficients"](*model)
            for p in (*curve["PRIMES"][:11], 997):
                f, g = list(base), omit(base, p)
                a = base[p]
                for j in range(5):
                    with self.subTest(model=model, p=p, depth=j):
                        if h % p == 0:
                            self.assertEqual(g, f)
                            # Multiplying by the polynomial again would change the square.
                            if p*p < len(f):
                                self.assertEqual(column(f, p, 0)[p*p], f[p*p]+p)
                        else:
                            self.assertEqual(g, column(f, p, a))
                            self.assertEqual(column(g, p, -a), column(f, p*p, a*a-2*p))
                            t = total(f)
                            self.assertEqual(total(g), [
                                x - a*spaced(t, p, n) + p*spaced(t, p*p, n)
                                for n, x in enumerate(t)])
                    f, g = divisors(f), divisors(g)

    def test_finite_omissions(self):
        primes = (2, 3, 5, 5, 7, 13, 19, 23, 31)
        for model in MODELS:
            h = curve["omitted"](*model)
            base = curve["coefficients"](*model)
            f, g = list(base), omit(base, prod(primes))
            for j in range(5):
                for order in (primes, reversed(primes)):
                    mask, result = h, f
                    for p in order:
                        if mask % p:
                            result = column(result, p, base[p])
                        mask *= p
                    self.assertEqual(result, g, (model, j))
                f, g = divisors(f), divisors(g)

    def test_contraction(self):
        for model in MODELS:
            h = curve["omitted"](*model)
            for p in curve["PRIMES"]:
                if h % p:
                    a = p+1-curve["count"](*model, p)
                    self.assertEqual(a, curve["coefficients"](*model)[p])
                    self.assertLessEqual(abs(a), p)
                    self.assertLessEqual(abs(a*a-2*p), p*p-2)
        # Check the entire allowed trace interval, including its extreme values.
        for p in curve["PRIMES"][1:25]:
            for a in range(-p, p+1):
                self.assertLessEqual(abs(a*a-2*p), p*p-2)
        # At two the trace zero gives no strict contraction.
        self.assertGreater(abs(0-2*2), 2**2-2)

    def test_two_offsets(self):
        f = curve["coefficients"](-1, 1)
        t = total(f)
        for p in (5, 7, 11, 13):
            m, c = p*p, f[p]**2-2*p
            h = total(column(column(f, p, f[p]), p, -f[p]))
            # R/k is the largest normalized absolute total at a strictly earlier index.
            R, k = 0, 1
            for n in range(1, len(f)):
                y, z = spaced(t, m, n), spaced(t, m*m, n)
                self.assertEqual(t[n]-h[n], c*y-m*z)
                self.assertLessEqual(m*k*abs(y), R*n*n)
                self.assertLessEqual(m*m*k*abs(z), R*n*n)
                self.assertLessEqual(m*k*abs(t[n]-h[n]), (m-1)*R*n*n)
                if k*abs(t[n]) > R*n*n:
                    R, k = abs(t[n]), n*n

    def test_stride_cost(self):
        for f in (curve["coefficients"](-1, 1), [0, -1, 5, -9, 0, 6, 7, -3]):
            t = total(f)
            for p in (1, 2, 3, 5, 7, 25, 49, 997, len(f)+1):
                for n, v in enumerate(total(stride(f, p))):
                    q, r = divmod(n, p)
                    i = max(0, q-1)
                    self.assertEqual(v, (p-r-1)*t[i] + (r+1)*t[q])
                    # Least common bound R/k on |t[j]|/j² at these two endpoints.
                    k = max(1, i*i)*max(1, q*q)
                    R = max(abs(t[i])*max(1, q*q), abs(t[q])*max(1, i*i))
                    self.assertLessEqual(p*k*abs(v), R*n*n)

    def test_early_sign_change(self):
        base = curve["coefficients"](0, 217**3)
        before, after = total(base), total(omit(base, 19))
        self.assertEqual(before[:19], after[:19])
        self.assertEqual((base[19], before[19], after[19]), (-8, 25, 33))
        self.assertEqual((before[25], after[25]), (-10, 46))


if __name__ == "__main__":
    unittest.main()
