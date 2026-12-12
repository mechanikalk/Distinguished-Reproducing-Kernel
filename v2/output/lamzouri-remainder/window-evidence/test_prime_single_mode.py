"""Independent checks of both the block evaluation and the spectral predicate."""

from math import factorial, gcd, isqrt
import unittest

from flint import fmpz_poly

from prime_single_mode import factorial_frequency, is_prime, structured_primality


def trial_prime(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


class PrimeModeTests(unittest.TestCase):
    def test_small_integers(self):
        for n in range(-4, 10_001):
            self.assertEqual(is_prime(n), trial_prime(n), n)

    def test_structured_candidates(self):
        for p in range(2, 32):
            n = (1 << p) - 1
            self.assertEqual(structured_primality(n), trial_prime(n), n)
        for b in range(1, 21):
            n = (1 << (2 * b)) - (1 << b) + 1
            self.assertEqual(structured_primality(n), trial_prime(n), n)
        self.assertTrue(is_prime(18446744069414584321))
        self.assertTrue(is_prime((1 << 127) - 1))
        self.assertFalse(is_prime((1 << 67) - 1))
        self.assertIsNone(structured_primality(221))

    def test_factorial_including_fourth_powers(self):
        for a in (2, 3, 7, 16, 31, 64, 101):
            for n in range(a ** 4 - 2, a ** 4 + 3):
                s = isqrt(isqrt(n)) + 1
                self.assertEqual(factorial_frequency(n), factorial(s * s) % n, n)

    def test_exact_fourier_sample(self):
        # ζ_n^m has order d = n/gcd(n,m). The monic cyclotomic remainder
        # is an exact representation of its sample, even for d = 1.
        for n in range(5, 502, 2):
            m = factorial_frequency(n)
            d = n // gcd(n, m)
            modulus = fmpz_poly.cyclotomic(d)
            units = fmpz_poly([int(gcd(n, k) == 1) for k in range(n)])
            target = fmpz_poly([0] + [1] * (n - 1))
            sample = units % modulus
            self.assertEqual(sample == -1, trial_prime(n), n)
            self.assertEqual(sample == target % modulus, is_prime(n), n)

    def test_pseudoprimes_squares_and_close_factors(self):
        for n in (105, 341, 561, 1105, 1729, 2047, 3215031751,
                  1000003 ** 2, 1000003 * 1000033, 10**12 + 39):
            self.assertEqual(is_prime(n), trial_prime(n), n)


if __name__ == "__main__":
    unittest.main()
