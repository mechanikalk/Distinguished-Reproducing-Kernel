"""Independent integer and rational checks of the diagonal interpretation."""
from fractions import Fraction
from math import isqrt
from unittest import TestCase, main


def length(k):
    lo, hi = 0, k + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= k:
            lo = mid
        else:
            hi = mid
    if lo**3 != k or lo <= 1 or isqrt(lo - 1)**2 != lo - 1:
        raise ValueError(k)
    return isqrt(lo - 1)


class Diagonal(TestCase):
    def test_exact_sections(self):
        for s in (2, 3, 7):
            direct = recovered = Fraction(0)
            for n in range(1, 257):
                k = (1 + n * n)**3
                self.assertEqual(length(k), n)
                direct += Fraction(1, n**s)
                recovered += Fraction(1, length(k)**s)
                self.assertEqual(direct, recovered)

    def test_origin_and_wrong_scales(self):
        for k in (0, 1, 7, 9, 16, 27, 250):
            with self.assertRaises(ValueError):
                length(k)

    def test_trapezoid_remainder(self):
        # For positive integer s the integral on every unit interval is rational.
        for s in (2, 3, 4, 7, 11):
            for n in range(1, 128):
                step = (Fraction(1, n**s) + Fraction(1, (n+1)**s)) / 2
                integral = (Fraction(1, n**(s-1)) - Fraction(1, (n+1)**(s-1))) / (s-1)
                bound = Fraction(s, 8) * (Fraction(1, n**(s+1)) - Fraction(1, (n+1)**(s+1)))
                self.assertLessEqual(abs(step-integral), bound)


if __name__ == "__main__":
    main()
