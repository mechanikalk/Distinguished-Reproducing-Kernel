"""Independent rational checks of the two interval tests and example."""
from fractions import Fraction as F
from itertools import product
from unittest import TestCase, main


def in_band(n, m):
    # Square the distance from the center, leaving n untouched.
    return (n + 1 - m)**2 <= 4*n


def pair_mul(a, b):
    x, y = a
    u, v = b
    return x*u - y*v, x*v + y*u


class Windows(TestCase):
    def test_signed_interval(self):
        # Compare t² ≤ 4n with the two *signed* tests at rational roots n=b².
        for k, h in product(range(2, 35), range(-1, 80)):
            b = F(k, 4)
            for m in (F(h, 3), (b - 1)**2, (b + 1)**2):
                self.assertEqual(in_band(b*b, m), (b-1)**2 <= m <= (b+1)**2)

    def test_cover(self):
        # m ≤ H5 and m ≥ L2, determining the sign before squaring.
        for j in range(0, 12 * 512 + 1):
            m = F(j, 512)
            above = m >= 3 or (3-m)**2 <= 8
            below = m <= 6 or (m-6)**2 <= 20
            self.assertEqual(above and below, in_band(2, m) or in_band(5, m))
        self.assertTrue(in_band(2, 2) and in_band(5, 2))

    def test_sample(self):
        s = (F(1, 2), F(1, 2))
        d = (2*s[0]-1, 2*s[1])
        self.assertEqual(pair_mul(d, d), (-1, 0))
        p, q = (1, 1), (1, -1)
        self.assertEqual(pair_mul(p, q), (2, 0))
        self.assertEqual(tuple(x+y for x, y in zip(pair_mul(p, p), pair_mul(q, q))), (0, 0))
        # M=1 in the analytic bound reduces to |s(s-1)| ≥ 4(1+Re s).
        u, v = pair_mul(s, (s[0]-1, s[1]))
        self.assertLess(u*u + v*v, (4*(1+s[0]))**2)

    def test_strip_exclusion(self):
        # H5 = 6 + 2√5 < 11 < 15. The first inequality is exact.
        self.assertLess(4 * 5, (11 - 6)**2)
        self.assertLess(11, 16 - 1)


if __name__ == "__main__":
    main()
