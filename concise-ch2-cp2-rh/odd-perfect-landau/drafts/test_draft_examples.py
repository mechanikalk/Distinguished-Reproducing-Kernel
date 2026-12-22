"""Independent examples for the unverified drafts. Run from this directory."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from test_examples import divisors, gcd, powers, prime


class TowerAndNearExamples(unittest.TestCase):
    @staticmethod
    def later(y):
        n = y*y + 1
        return next(z for z in range(y+2, 2*n, 2) if gcd(n, z*z + 1) > 1)

    def test_full_prime_power_matters_at_the_same_length(self):
        u = sum(divisors(3**4))
        self.assertEqual(u, 11**2)
        self.assertTrue(prime(5) and prime(251))
        small = sum(5**i for i in range(5))
        self.assertEqual(small % 11, 0)
        self.assertNotEqual(small % u, 0)
        self.assertTrue(3 < 5 < u)
        large = sum(251**i for i in range(5))
        self.assertEqual(large % u, 0)
        self.assertGreater(251, u)
        self.assertNotEqual(set(powers(large)), {11})

    def test_bucket_endpoints_and_the_strict_step(self):
        for j in (2, 3, 7):
            def label(x):
                return next(i for i in range(8) if x <= j**(i+1))
            self.assertLessEqual(36*j*j, j**8)
            self.assertEqual(label(1), label(j))
            for i in range(1, 8):
                self.assertEqual(label(j**i), i-1)
                self.assertEqual(label(j**i+1), i)
            for x in range(1, 36*j*j+1):
                if j*x < j**8:
                    self.assertLess(label(x), label(j*x+1))

    def test_total_uses_a_divisor_of_the_half_reading(self):
        r, k, C = 13, 4, 9
        p = sum(r**j for j in range(k+1))
        Z = (p+1)//2
        self.assertEqual(Z, 15471)
        self.assertEqual(Z % C, 0)
        self.assertEqual(sum(divisors(C)), r)
        m = len(powers(r-1))
        self.assertEqual(m, 2)
        self.assertEqual((r-1) % (powers(C)[3]+1), 0)
        self.assertLessEqual(len(powers(C)), 2+8*m)
        self.assertTrue(prime(p))
        self.assertNotEqual(sum(divisors(Z)), r**k)

    def test_single_base_divisibility_loses_the_power(self):
        r, k = 13, 10
        Z = (sum(r**j for j in range(k+1))+1)//2
        self.assertEqual(Z % 3, 0)
        self.assertNotEqual(Z % 9, 0)
        self.assertEqual(sum(divisors(9)), r)

    def test_composite_at_the_allowed_shortfall(self):
        x, q, p, y = 36, 1297, 5333, 2630
        self.assertEqual(y, 2*q+x)
        self.assertEqual(q, x*x+1)
        self.assertEqual(powers(y*y+1), {q: 1, p: 1})
        z = self.later(y)
        self.assertEqual(z, 5152)
        self.assertEqual(z+3*x, 2*y)
        self.assertLessEqual((x+9)**2, y)
        self.assertLess(z+3*(x-1), 2*y)

    def test_one_prime_parent_does_not_force_late_contact(self):
        x, q, y = 24, 577, 1178
        self.assertEqual(y, 2*q+x)
        self.assertTrue(prime(q) and q == x*x+1)
        self.assertEqual(powers(y*y+1), {5: 1, 13: 1, 37: 1, q: 1})
        self.assertLessEqual((x+9)**2, y)
        self.assertLess(self.later(y)+3*x, 2*y)

    def test_extraction_above_the_requested_bound(self):
        for m in (0, 1, 12, 35):
            b = 2*(m*m+1)+m
            self.assertLess(b, 2630)
            self.assertLess(m, 36)
        self.assertEqual(2*(36*36+1)+36, 2630)
        self.assertGreater(self.later(90), 2*90)
        self.assertTrue(prime(90*90+1))


if __name__ == "__main__":
    unittest.main()
