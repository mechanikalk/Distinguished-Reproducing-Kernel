"""Small independent examples. These computations supply no premise to Lean."""
from math import gcd, isqrt, lcm
import unittest


def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def avoids(x, bound):
    return all((x*x + 1) % p for p in range(2, bound + 1) if prime(p))


def powers(n):
    result = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            result[p] = result.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        result[n] = 1
    return result


class FirstRowExamples(unittest.TestCase):
    def test_return_by_both_turns(self):
        # Multiplication by z and the inverse of multiplication by its
        # adjoint are paired. Read the latter backwards at the unit.
        for x in range(81):
            rows = set()
            for i in (-1, 1):
                a, b = x, i
                c, d = x, -i
                rows.add((a*c-b*d, a*d+b*c))
            self.assertEqual(rows, {(x*x+1, 0)})

    def test_one_new_mark_does_not_force_return(self):
        seen = set()
        history = {}
        for x in range(2, 1201, 2):
            row = x*x+1
            marks = set(powers(row))
            first = marks - seen
            self.assertEqual(first, {p for p in marks if x < p})
            self.assertLessEqual(len(first), 1)
            self.assertEqual(row in first, prime(row))
            history[x] = first
            seen.update(marks)
        self.assertEqual([history[x] for x in (2, 8, 10, 18)], [{5}, {13}, {101}, set()])

    def test_earlier_inputs_must_use_the_even_scan(self):
        # If both parities enter the earlier scan then 13 is already
        # seen at five and fails to be new at the diamond.
        self.assertEqual((5*5+1) % 13, 0)
        self.assertEqual((8*8+1) % 13, 0)
        self.assertTrue(all((x*x+1) % 13 for x in range(0, 8, 2)))


class TransferExamples(unittest.TestCase):
    def test_root_trace_weights(self):
        for r, q, s in ((13, 3, 3), (11, 3, 5), (1093, 3, 7), (13, 2, 12)):
            rows = [q**i for i in range(s)]
            roots = {z for z in range(r) if pow(z, s, r) == 1}
            self.assertEqual({a % r for a in rows}, roots)
            for z in roots:
                weights = [0]*s
                for n in range(1, s+1):
                    weights = [z*u + a**(n-1) for a, u in zip(rows, weights)]
                    for a, u in zip(rows, weights):
                        self.assertEqual(a*u + z**n, z*u + a**n)
                    self.assertEqual(sum(weights) % r, s*pow(z, n-1, r) % r)
                self.assertEqual([a % r for a, u in zip(rows, weights) if u % r], [z])
        # At composite modulus 15 the two rows 1 and 4 miss the root 11.
        self.assertEqual((4**2 % 15, 11**2 % 15), (1, 1))
        self.assertEqual([(11+a) % 15 for a in (1, 4)], [12, 0])

    def test_orbit_quarter_words(self):
        for z, r, a, g in ((5, 3, 4, 2), (11, 4, 5, 3), (29, 7, 7, 3),
                           (41, 3, 8, 4), (127, 22, 9, 3)):
            self.assertEqual(pow(r, a, z), 1)
            self.assertEqual((r + pow(r, g, z)) % z, 2)
            words = set()
            for t in range(z):
                row = [t*pow(r, i, z) % z for i in range(a)]
                for i, x in enumerate(row):
                    self.assertEqual((2*x - row[(i+1) % a] - row[(i+g) % a]) % z, 0)
                words.add(tuple(4*x//z for x in row))
            self.assertEqual(len(words), z)
            self.assertLessEqual(z, 4**a)

    def test_orbit_offsets_need_fine_digits(self):
        # Modulo 41 the orbit of 3 has period eight and 3 + 3^4 returns to two.
        rows = [[t*pow(3, i, 41) % 41 for i in range(8)] for t in range(41)]
        hits = 0
        for t, row in enumerate(rows):
            for other in rows[:t]:
                if all(4*row[i]//41 == 4*other[i]//41 for i in (0, 1, 4)):
                    x, y, z = (41 + row[i] - other[i] for i in (0, 1, 4))
                    self.assertEqual(2*x, y+z)
                    hits += 1
        self.assertGreater(hits, 0)
        # Halves match at every index but leave a whole modulus in the equality of sums.
        halves = [tuple(2*x//41 for x in rows[t]) for t in (1, 15)]
        self.assertEqual(*halves)
        x, y, z = (41 + rows[1][i] - rows[15][i] for i in (0, 1, 4))
        self.assertEqual(y + z - 2*x, 41)

    def test_orbit_period_alone_allows_collision(self):
        # At modulus 17 an order-two return has only 4^2 possible words.
        self.assertEqual(pow(16, 2, 17), 1)
        words = [tuple(4*(t*pow(16, i, 17) % 17)//17 for i in range(2)) for t in (1, 2)]
        self.assertEqual(words, [(0, 3), (0, 3)])
        self.assertFalse(any((16 + pow(16, g, 17)) % 17 == 2 for g in range(2)))

    def test_repeated_sum_size_threshold(self):
        for q in (3, 5, 7, 11):
            for j in (2, 4, 6, 10):
                r = sum(q**i for i in range(j+1))
                for a in (1, 2, 3, 5):
                    z = q**a - 1
                    self.assertLessEqual(sum(z**i for i in range(j+1)), (z+1)**j)
                    self.assertLess((z+1)**j, r**a)

    def test_batch_gcd_and_whole_norms(self):
        for a, b, n in ((2, 0, 0), (2, 0, 12), (4, 2, 5), (6, 8, 4), (2, 18, 7)):
            for m in (a*n+b, a*n+b+7):
                factorial = 1
                for k in range(1, m+1):
                    factorial *= k
                norms = [(a*j+b)**2+1 for j in range(1, n+1)]
                total = 1
                for s in norms:
                    total *= s
                w = pow(factorial**3, lcm(*range(1, m*m+1)), total)
                g = gcd(w-1, total)
                seen = set()
                expected = 1
                for s in norms:
                    self.assertEqual(g % s == 0, s > m and prime(s))
                    keep = [p for p in powers(s) if p > m]
                    self.assertLessEqual(len(keep), 1)
                    self.assertEqual(bool(keep), w % s != 0)
                    for p in keep:
                        self.assertNotIn(p, seen)
                        self.assertNotEqual(total % (p*p), 0)
                        seen.add(p)
                        expected *= p
                self.assertEqual(g, expected)

    def test_double_band_result(self):
        for n in range(2, 13):
            m = n*n+1
            total = expected = factorial = 1
            for x in range(2, 2*n+1, 2):
                s = x*x+1
                total *= s
                if n < x and prime(s):
                    expected *= s
            for k in range(1, m+1):
                factorial *= k
            # The exponent can be replaced by any positive multiple.
            t = lcm(*range(1, m*m+1))
            for multiple in (1, 2):
                w = pow(factorial**3, multiple*t, total)
                self.assertEqual(gcd(w-1, total), expected)
                g = gcd(w-1, total)
                self.assertEqual(g % 101 == 0, 5 <= n < 10)
                earlier = 1
                for x in range(2, n+1, 2):
                    earlier *= x*x+1
                self.assertEqual(gcd(g, earlier), 1)
        self.assertEqual(expected, 197*257*401*577)

    def test_double_band_endpoints(self):
        # At n=10 the norm of 10 is the cutoff itself.
        self.assertTrue(prime(101))
        self.assertEqual(ProjectorExamples.reading(101, 10), 0)
        self.assertEqual(ProjectorExamples.reading(101, 20), 1)
        # At n=9 the last input has the repeated cube 25*13.
        self.assertEqual(ProjectorExamples.reading(82, 18), 0)

    def test_batch_sign_and_cutoff_are_needed(self):
        # Opposite roots below five repeat the prime if parity varies.
        self.assertEqual(((2**2+1)*(3**2+1)) % 25, 0)
        # With a cutoff of four, the later even root eight repeats five.
        self.assertEqual(((2**2+1)*(8**2+1)) % 25, 0)
        # The second even input alone can also contain a square.
        self.assertEqual((18**2+1) % 25, 0)

    def test_changing_the_scan_changes_the_question(self):
        # At x=10 the unit reading is present at 10 but absent at 101.
        self.assertEqual(ProjectorExamples.reading(10, 10), 1)
        self.assertEqual(ProjectorExamples.reading(101, 10), 0)
        # At the diamond a proper part persists without a unit reading.
        self.assertEqual([ProjectorExamples.reading(m, 8) for m in range(8, 13)], [40]*5)
        self.assertEqual(ProjectorExamples.reading(13, 8), 0)


class FaceExamples(unittest.TestCase):
    @staticmethod
    def faces(x):
        n = x*x + 1
        # One point per orbit under multiplication by a unit.
        # Subtract b(x ± i) with the corresponding sign of b.
        pairs = {}
        for a in range(1, x + 1):
            b = isqrt(n - a*a)
            if a*a + b*b == n:
                pairs[a, b] = gcd(n, x*b - a), gcd(n, x*b + a)
        return pairs

    def test_every_split_once(self):
        for x in range(2, 221, 2):
            n = x*x + 1
            pairs = self.faces(x)
            self.assertEqual(pairs[x, 1], (n, 1))
            self.assertEqual(pairs[1, x], (1, n))
            self.assertEqual(sorted(pairs.values()), [(d, n//d) for d in divisors(n)])
            self.assertEqual(len(pairs) == 2, prime(n))

    def test_two_disjoint_copies(self):
        for x in range(2, 41, 2):
            n = x*x + 1
            for y in (x + 2*n, x + 6*n):
                k, rem = divmod(y*y + 1, n)
                self.assertEqual(rem, 0)
                self.assertGreater(k, n)
                old = set(self.faces(x).values())
                new = set(self.faces(y).values())
                left = {(p, q*k) for p, q in old}
                right = {(p*k, q) for p, q in old}
                self.assertTrue(left.isdisjoint(right))
                self.assertTrue((left | right) <= new)
                self.assertEqual(len(left | right), 2*len(old))
        # A common factor of the norm and its multiplier is allowed.
        self.assertEqual(gcd(5, (32*32 + 1)//5), 5)
        self.assertGreater(len(self.faces(32)), 2*len(self.faces(2)))

    def test_orientation_and_repetition(self):
        self.assertEqual(self.faces(8), {(8, 1): (65, 1), (7, 4): (5, 13),
                                        (4, 7): (13, 5), (1, 8): (1, 65)})
        self.assertEqual(sorted(self.faces(18).values()),
                         [(1, 325), (5, 65), (13, 25), (25, 13), (65, 5), (325, 1)])
        internal = [(p, q) for p, q in self.faces(246).values() if min(p, q) > 1]
        self.assertTrue(internal)
        self.assertTrue(all(min(p, q) > 6 for p, q in internal))


class ContributionExamples(unittest.TestCase):
    def test_one_or_no_exact_contribution(self):
        # Two genuine pure readings, one with each outcome of the descent.
        self.assertEqual(sum(divisors(9)), 13)
        self.assertEqual(sum(divisors(81)), 11**2)
        self.assertEqual(pow(81, 5, 11**2), 1)
        self.assertNotEqual(5 % 11, 0)
        for q in range(3, 52, 2):
            if not prime(q):
                continue
            for j in range(2, 11, 2):
                length = j + 1
                total = (q**length - 1)//(q - 1)
                factors = powers(total)
                if len(factors) != 1:
                    continue
                r, exponent = next(iter(factors.items()))
                self.assertNotEqual(length % r, 0)
                if exponent > 1:
                    self.assertEqual(pow(q**j, length, r*r), 1)
                else:
                    weight = 2*j*(q-1)
                    self.assertLess(length, weight)
                    self.assertLess(weight, r)
                    self.assertNotEqual((weight - length) % r, 0)

    def test_cycle_first_correction(self):
        for r, k in ((3, 2), (7, 4), (13, 4), (17, 4), (59, 2)):
            p = sum(r**i for i in range(k+1))
            self.assertTrue(prime(p))
            c = (p+1)//2
            self.assertEqual(2*(c-1) % (r*r), r)
            self.assertNotEqual(sum(divisors(c)), r**k)
            for length in range(1, 2*r+1):
                self.assertEqual(2*pow(c, length, r*r) % (r*r), (2+r*length) % (r*r))
                self.assertEqual(pow(c, length, r*r) == 1, length % r == 0)

    def test_length_bounds_in_paper(self):
        # Check each bit length separately, then check the growth step.
        bases = [p for p in range(3, 201, 2) if prime(p)]
        for bits in range(11, 201):
            count, product = 0, 1
            for length in reversed(bases[1:]):
                if length <= bits and bases[count]**(length-1) < 2**bits:
                    count += 1
                    product *= length
            self.assertLess((2*count*product)**4, 2**(3*(bits-1)))
        self.assertLess((8*200**6)**4, 2**197)
        self.assertLess(201**24, 2*200**24)


class ProjectorExamples(unittest.TestCase):
    @staticmethod
    def reading(m, x, multiple=1):
        a = 1
        for i in range(1, m + 1):
            a *= i
        t = lcm(*range(1, m*m + 1))
        return pow(a**3, t * multiple, x*x + 1)

    def test_same_power_for_all_norms(self):
        for m in range(1, 26):
            for x in range(1, m + 1):
                n = x*x + 1
                v = self.reading(m, x)
                self.assertEqual(v*v % n, v)
                self.assertEqual(v, self.reading(m, x, 3))
                self.assertEqual(v == 1, m < n and prime(n))
                self.assertTrue(v in (0, 1) or v > m)

    def test_recovery_including_multiplicities(self):
        for m in range(1, 30):
            for x in range(1, m + 1):
                n = x*x + 1
                v = self.reading(m, x)
                high = [p for p in powers(n) if m < p]
                self.assertLessEqual(len(high), 1)
                p = high[0] if high else 1
                self.assertEqual((gcd(n, v - 1), gcd(n, v)), (p, n//p))
                self.assertEqual(v != 0, bool(high))
        self.assertEqual(self.reading(32, 32), 575)
        self.assertEqual(gcd(1025, 575), 25)

    def test_three_different_outcomes(self):
        self.assertEqual(self.reading(8, 8), 40)
        self.assertEqual(self.reading(10, 10), 1)
        self.assertEqual(self.reading(18, 18), 0)
        self.assertEqual((40 % 5, 40 % 13), (0, 1))

    def test_old_exponent_can_change_under_squaring(self):
        a = 1
        for i in range(1, 119):
            a *= i
        n = 118**2 + 1
        old, new = pow(a, a*a, n), self.reading(118, 118)
        self.assertEqual((old, old*old % n), (10875, 600))
        self.assertEqual((new, new*new % n), (3900, 3900))

    def test_constant_up_to_the_prime(self):
        for x in range(1, 17):
            n = x*x + 1
            p = max(powers(n))
            start = self.reading(x, x)
            for m in range(x, min(n + 1, 50)):
                self.assertEqual(self.reading(m, x), start if m < p else 0)
        self.assertEqual([self.reading(m, 8) for m in range(8, 14)], [40]*5 + [0])

    def test_reflection_controls_the_width(self):
        for x in range(1, 501):
            p = max(powers(x*x + 1))
            if p > x:
                self.assertEqual(((p - x)**2 + 1) % p, 0)
                self.assertGreater((p - x)**2 + 1, x)
                self.assertGreater(p, x + isqrt(x - 1))
        # The even input 12 exceeds 3²+1, with unchanged nonunit value.
        self.assertEqual([self.reading(m, 12) for m in range(12, 16)], [30]*4)

    def test_one_fifth_cutoff(self):
        for m in range(2, 49):
            for x in range(2, m + 1, 2):
                n = x*x + 1
                if n <= 5*m:
                    v = self.reading(m, x)
                    self.assertIn(v, (0, 1))
                    self.assertEqual(v == 1, m < n and prime(n))
        # At x=8, endpoints 12 and 13 straddle N/5 exactly.
        self.assertEqual(self.reading(12, 8), 40)
        self.assertEqual(self.reading(13, 8), 0)
        # An odd input can leave the cofactor two.
        self.assertEqual(self.reading(3, 3), 6)

    def test_rounded_even_endpoint(self):
        for x in range(2, 22, 2):
            n = x*x + 1
            m = max(x, (n + 4)//5)
            self.assertLess(m, n)
            self.assertLessEqual(n, 5*m)
            self.assertEqual(self.reading(m, x) > 0, prime(n))
        self.assertLessEqual(65, 6*12)
        self.assertFalse(prime(65))
        self.assertNotEqual(self.reading(12, 8), 0)

    def test_final_endpoint(self):
        for x in range(1, 10):
            self.assertEqual(self.reading(x*x, x), int(prime(x*x + 1)))


class PureDivisorExamples(unittest.TestCase):
    def test_idempotence_under_a_pure_sum(self):
        examples = []
        for x in range(2, 801):
            support = powers(sum(divisors(x)))
            if len(support) == 1:
                r = next(iter(support))
                self.assertEqual((x*x - x) % (r - 1), 0)
                examples.append((x, r))
        self.assertIn((9, 13), examples)
        self.assertIn((81, 11), examples)
        self.assertEqual(9 % 12, 9)

    def test_length_for_a_power_sum(self):
        examples = []
        for q in range(2, 50):
            if not prime(q):
                continue
            s = 1
            for j in range(1, 10):
                s = q*s + 1
                support = powers(s)
                if len(support) == 1 and 2 not in support:
                    r = next(iter(support))
                    self.assertTrue(prime(j + 1))
                    self.assertNotEqual(q % r, 1)
                    self.assertEqual(pow(q, j + 1, r), 1)
                    if s == r:
                        self.assertEqual((r - 1) % (q*q), q)
                    examples.append((q, j, r, support[r]))
        self.assertIn((3, 4, 11, 2), examples)

    def test_oddness_and_return_are_needed(self):
        self.assertEqual(sum(divisors(3)), 2**2)
        self.assertEqual(3 % 2, 1)
        self.assertEqual(sum(divisors(9)), 13)
        self.assertNotEqual(9 % 13, 1)
        self.assertEqual(powers(9), {3: 2})
        self.assertEqual((1 + 7 + 7**2 + 7**3 + 7**4) % 6, 5)
        self.assertNotEqual(sum(divisors(1401)), 7**4)


class BandExamples(unittest.TestCase):
    @staticmethod
    def product(m):
        a = 1
        for d in range(1, m+1):
            a *= d
        return a

    @staticmethod
    def hit(a, x):
        return pow(a, a*a, x*x+1) == 1

    def test_primes_across_the_square(self):
        for m in range(1, 70):
            a = self.product(m)
            for p in range(2, m*m+2):
                self.assertEqual(gcd(a, p) == 1, m < p and prime(p))
        # The upper bound is material.
        self.assertEqual(gcd(self.product(4), 25), 1)
        self.assertFalse(prime(25))

    def test_simultaneous_returns(self):
        for m in range(1, 80):
            a = self.product(m)
            for x in range(1, m+1):
                p = x*x+1
                self.assertEqual(self.hit(a, x), m < p and prime(p))
        self.assertEqual([x for x in range(1, 7) if self.hit(720, x)], [4, 6])

    def test_return_lifetime(self):
        for x in range(1, 13):
            p = x*x+1
            at = {m for m in range(x, p+4) if self.hit(self.product(m), x)}
            self.assertEqual(at, set(range(x, p)) if prime(p) else set())

    def test_square_of_the_exponent_base(self):
        # With m=x=2 the unsquared exponent misses the prime 5.
        self.assertEqual(pow(2, 2, 5), 4)
        self.assertEqual(pow(2, 4, 5), 1)
        # x outside the band can produce a false positive.
        self.assertEqual(pow(1, 1, 8**2+1), 1)
        self.assertFalse(prime(8**2+1))


class OutsideExamples(unittest.TestCase):
    @staticmethod
    def outside(x, m):
        p = x*x+1
        return lcm(*(d for d in range(1, m+1) if d % p))

    def test_single_shift(self):
        for x in range(1, 150):
            p = x*x+1
            w = lcm(*range(1, x+1))
            if gcd(w, p) > 1:
                self.assertFalse(prime(p))
                self.assertEqual(gcd(x, gcd(w, p)), 1)
            else:
                h = w*((-x*pow(w, -1, p)) % p)
                self.assertGreater(h, 0)
                self.assertEqual((x+h) % p, 0)
                self.assertTrue(all(h % d == 0 for d in range(1, x+1)))
                self.assertTrue(prime(p))

    def test_necessity_at_one_cutoff(self):
        # x and its norm are coprime. A shared factor of p and the
        # outside modulus rules out every proposed y by divisibility.
        for x in range(1, 50):
            p = x*x+1
            self.assertEqual(gcd(x, p), 1)
            self.assertEqual(gcd(self.outside(x, p), p) == 1, prime(p))

    def test_transfer_and_cost(self):
        for x in range(2, 60, 2):
            p = x*x+1
            if not prime(p):
                continue
            for m in (0, 1, 3, 4, 7, 16, 31, 40):
                w = self.outside(x, m)
                y = x+w*(p+(-x*pow(w, -1, p)) % p)
                self.assertGreater(y, max(x, m))
                self.assertEqual(y % p, 0)
                self.assertEqual(gcd(y*y+1, p), 1)
                for d in range(1, m+1):
                    if d % p:
                        self.assertEqual(y % d, x % d)
                    if d > 1:
                        self.assertNotEqual((y*y+1) % d, 0)
                if m >= 4:
                    self.assertGreaterEqual(w, (m-3)*(m-2))

    def test_same_tests_both_outcomes(self):
        for y in (110, 290):
            self.assertEqual(y % 5, 0)
            self.assertEqual((y-2) % self.outside(2, 6), 0)
            self.assertEqual(gcd(y*y+1, 5), 1)
            for u in range(1, 7):
                a = 2*y*u-u*u+1
                self.assertNotEqual(isqrt(a)**2, a)
                if u > 1:
                    self.assertNotEqual((y*y+1) % u, 0)
        self.assertTrue(prime(110**2+1))
        self.assertEqual(290**2+1, 37*2273)
        self.assertFalse(prime(290**2+1))


class CorrectionExamples(unittest.TestCase):
    @staticmethod
    def scan(r, blocks):
        d, u = 1, 0
        for q, j in blocks:
            if sum(q**i for i in range(j+1)) == r:
                d, u = (j+1)*d, j*(q-1)*d+(j+1)*u
        return d, u

    def test_exact_and_skipped_readings(self):
        for q, j, r, scale in ((3, 2, 13, 1), (3, 4, 11, 5), (3, 6, 1093, 1)):
            self.assertTrue(prime(r))
            reading = sum(divisors(q**j))
            self.assertEqual(set(powers(reading)), {r})
            d, u = self.scan(r, [(q, j)])
            self.assertEqual((r-1) % d, 0)
            self.assertEqual(gcd(d*scale, r), 1)
            self.assertEqual(pow(q**j, d*scale, r*r), (1+r*u*scale) % (r*r))
            self.assertNotEqual((2*u-d) % r, 0)

    def test_combining_local_corrections(self):
        # The second sum is a multiple of 13² with another factor.
        # Only the local power identity is being tested here.
        r = 13
        self.assertEqual(191**2+191+1, 217*r*r)
        self.assertEqual(pow(191**2, 3, r*r), 1)
        blocks = [(3, 2), (191, 2)]
        for order in (blocks, blocks[::-1]):
            d, u = self.scan(r, order)
            self.assertEqual((d, u), (3, 4))
            self.assertEqual(pow(3**2*191**2, 3*d, r*r), (1+3*r*u) % (r*r))

    def test_lengths_and_scale(self):
        y = sum(divisors(3**6))
        self.assertEqual(y, 2*546+1)
        self.assertEqual(y, 1093)
        lengths = {}
        for q in range(3, 60, 2):
            if not prime(q):
                continue
            for j in range(2, 11, 2):
                r = sum(q**i for i in range(j+1))
                if r > 10**8 or not prime(r):
                    continue
                self.assertTrue(prime(j+1))
                self.assertEqual((r-1) % (j+1), 0)
                self.assertNotIn((r, j+1), lengths)
                lengths[r, j+1] = q
                if j >= 6:
                    self.assertGreaterEqual(r, y)
        self.assertEqual(lengths[y, 7], 3)


class Examples(unittest.TestCase):
    def test_other_coordinates(self):
        for y in range(2, 301, 2):
            n = y*y+1
            pairs = set()
            for a in range(2, y):
                b = isqrt(n-a*a)
                if b > 1 and a*a+b*b == n:
                    pairs.add((a, b))
                    self.assertTrue(0 < y*b-a < y*b+a < n)
                    self.assertEqual((y*b-a)*(y*b+a) % n, 0)
                    u, v, k = y-b, y-a, a+b-y
                    self.assertGreater(min(u, v, k), 0)
                    self.assertEqual((k*k, u+v+k), (2*u*v+1, y))
            self.assertEqual(not pairs, prime(n))
        self.assertEqual(1+8*(1+17), 12**2+1)
        self.assertEqual(12**2+1, 9**2+8**2)
        # A unit shift leaves one coordinate at one.
        self.assertEqual(1+1*(1+3), 2**2+1)
        self.assertTrue(prime(5))

    def test_additive_generation(self):
        limit = 300
        pending = [(u, 0, 1) for u in range(limit)]
        generated = set()
        while pending:
            u, v, b = state = pending.pop()
            if state in generated or sum(state) > limit:
                continue
            generated.add(state)
            pending.append((v, u, b))
            if u:
                pending.append((u, v+2*u+2*b, 2*u+b))
            if u > b:
                pending.append((u, v+2*u-2*b, 2*u-b))
        direct = set()
        for u in range(limit):
            for v in range(limit-u):
                k = isqrt(2*u*v+1)
                if k*k == 2*u*v+1 and u+v+k <= limit:
                    direct.add((u, v, k))
                    if 0 < u <= v:
                        b = abs(2*u-k)
                        self.assertTrue(0 < b < k)
                        s = k+b if k > 2*u else k-b
                        self.assertIn((u, v-s, b), generated)
        self.assertEqual(generated, direct)
        hits = {u+v+k for u, v, k in generated if u and v}
        self.assertEqual({y for y in hits if y % 2 == 0},
                         {y for y in range(2, limit+1, 2) if not prime(y*y+1)})
        self.assertIn((1, 4, 3), generated)
        self.assertIn((3, 4, 5), generated)
        self.assertNotIn(3, hits)
        self.assertFalse(prime(3**2+1))

    def test_interval_transfer(self):
        def clear(m, bound, width):
            if not m:
                return bound+1
            d, h = 2*m, m*m-1
            length = d*(2*width+1)
            base = clear(m-1, bound+length**2+h, 2*width+1)
            root = isqrt(d*(base+width)-h)
            if root**2+h >= d*base:
                base += width+1
            return base

        for m in (0, 1, 2, 5, 12, 32):
            modulus = lcm(*range(1, m+1))
            for x, width in ((0, 0), (2, 3), (8, 21), (13, 60)):
                start = clear(m, 10**6, modulus+x+width)
                y = start+(modulus-start % modulus)+x
                self.assertGreater(y, 10**6)
                self.assertLessEqual(y, start+modulus+x)
                for i in range(width+1):
                    for u in range(1, m+1):
                        self.assertEqual(((x+i)**2+1) % u, ((y+i)**2+1) % u)
                        t = 2*u*(y+i)-u*u+1
                        self.assertNotEqual(t, isqrt(t)**2)

        # Prescribing the original norms forces all the new values
        # to be composite even with both gaps above the new cutoff.
        x, width = 2, 4
        m = (x+width)**2+1
        modulus = lcm(*range(1, m+1))
        start = clear(m, x, modulus+x+width)
        y = start+(modulus-start % modulus)+x
        for i in range(width+1):
            old, new = (x+i)**2+1, (y+i)**2+1
            self.assertTrue(1 < old < new)
            self.assertEqual(new % old, 0)
            for u in range(1, m+1):
                t = 2*u*(y+i)-u*u+1
                self.assertNotEqual(t, isqrt(t)**2)

    def test_transferred_block(self):
        self.assertTrue(prime(6**2+1))
        self.assertEqual(246**2+1, 73*829)
        for u in range(1, 7):
            self.assertEqual(240 % u, 0)
            for y in range(246, 252):
                t = 2*u*y-u*u+1
                self.assertNotEqual(t, isqrt(t)**2)
        self.assertEqual(246, 60+85+101)
        self.assertEqual(101**2, 2*60*85+1)
        self.assertEqual(246**2+1, 161**2+186**2)

    def test_simultaneous_escape(self):
        for m in range(8):
            multiple = lcm(*range(1, m*m+2))
            x = 6*multiple**2
            p = x*x+1
            length = multiple*(p+1)
            y = 6*length**2
            n = y*y+1
            self.assertTrue(m < x < y)
            self.assertTrue(1 < p < n)
            self.assertEqual(n % p, 0)
            self.assertTrue(all(n % d for d in range(2, m+1)))
            for u in range(1, m+1):
                square = 2*u*y-u*u+1
                self.assertNotEqual(isqrt(square)**2, square)

    def test_cycle_readings(self):
        a, p, c = 9, 13, 7
        self.assertEqual(sum(divisors(a)), p)
        self.assertEqual(p+1, 2*c)
        self.assertNotEqual(sum(divisors(c)), a)
        n = p*a*c
        self.assertLess(2*n, p**3)
        self.assertNotEqual(sum(divisors(n)), 2*n)
        for r in (3, 5, 7, 11, 13, 17, 19):
            for h in range(1, 7):
                a = r**h
                p = sum(r**i for i in range(h+1))
                self.assertLess((r-1)*p, r*a)
                if r >= 7:
                    self.assertLess(6*p, 7*a)
                    self.assertLess(3*p**3, 7*p*a*(p+1)//2)
                if prime(p):
                    self.assertEqual(gcd(r, p+1), 1)
                    self.assertLess((p+1)*a, p*p)
        for c in range(3, 800, 2):
            support = set(powers(sum(divisors(c))))
            self.assertNotIn(support, ({3}, {5}))

    def test_relative_image(self):
        for a in range(1, 16):
            for p in range(1, 51):
                b = a*p
                middle = [c for c in divisors(b) if a < c < b and c % a == 0]
                self.assertEqual(a < b and not middle, prime(p))
                self.assertEqual(middle, [a*d for d in divisors(p) if 1 < d < p])

    def test_unbounded_image_samples(self):
        for x in (1, 2, 3):
            p = x*x+1
            for m in range(4):
                step = lcm(*range(1, m+p+1))
                y = x+p*step
                n = y*y+1
                t = 1+step*(x+y)
                self.assertGreater(min(y, t), m)
                self.assertEqual(n, p*t)
                self.assertTrue(1 < p < n)
                q = next((d for d in range(2, isqrt(t)+1) if not t % d), t)
                self.assertGreater(q, m+p)
                self.assertTrue(prime(q))
                self.assertEqual(t % q, 0)
                for d in range(1, m+p+1):
                    self.assertEqual((x % d, p % d, 1 % d), (y % d, n % d, t % d))

    def test_prescribe_first_image(self):
        for x, q, z in ((0, 2, 1), (0, 5, 2), (1, 5, 2), (2, 13, 8), (1, 17, 4)):
            p = x*x+1
            self.assertGreater(q, p)
            self.assertEqual((z*z+1) % q, 0)
            v = lcm(*range(1, q))
            i = next(i for i in range(1, q+1) if (x+p*v*i) % q == z)
            for k in (0, 1, 1000):
                y = x+p*v*(i+k*q)
                t = (y*y+1)//p
                self.assertEqual(y*y+1, p*t)
                self.assertEqual(y % q, z)
                self.assertEqual(t % q, 0)
                for d in range(1, q):
                    self.assertEqual(x % d, y % d)
                    self.assertEqual(p % d, (y*y+1) % d)
                    self.assertEqual(t % d, 1 % d)
                if (x, q, k) == (1, 5, 0):
                    self.assertEqual((y, t), (97, 4705))
                if q == 13:
                    self.assertNotEqual(isqrt(q-1)**2, q-1)

    def test_prescription_converse(self):
        # Even a composite with a root cannot be the first nonunit hit.
        self.assertEqual((7*7+1) % 25, 0)
        for q in range(2, 43):
            for t in range(q, 800, q):
                if all(t % d == 1 % d for d in range(1, q)):
                    self.assertTrue(prime(q))
                if q == 25:
                    self.assertNotEqual(t % 5, 1)

    def test_immediate_residue_cost(self):
        for h in range(1, 150):
            r = min(powers(h+1))
            first = next(d for d in range(2, h+2) if prime(d) and h % d)
            self.assertLessEqual(first, r)
            self.assertEqual((h+1) % r, 0)
            self.assertNotEqual(h % r, 0)
        # Equal membership of the two norms can survive a change of input residue.
        self.assertNotEqual(0 % 3, 2 % 3)
        self.assertEqual([d for d in (2, 3) if 1 % d == 0],
                         [d for d in (2, 3) if 5 % d == 0])

    def test_image_cost(self):
        for y in range(1, 65):
            for x in range(y):
                q = next(d for d in range(2, y-x+2) if x % d != y % d)
                self.assertLessEqual(q, y-x+1)
                self.assertEqual(q == y*y+1, y == 1)
                if (y*y+1) % q == 0 and y > 1:
                    self.assertFalse(prime(y*y+1))

    def test_donor_returns(self):
        # Only local data are postulated here. None of these endpoints
        # is assumed to be an odd perfect number.
        for r in (3, 5, 7, 11, 13, 17, 19):
            for exponent in range(1, 7):
                a = r**exponent
                b = sum(r**i for i in range(exponent+1))
                self.assertEqual((r-1)*b+1, r*a)
                self.assertLess(2*b, 3*a)
                for p in powers(b):
                    j = b//p
                    v = lcm(j, a//gcd(a, p+1))
                    self.assertEqual((p+1)*v % a, 0)
                    if (p+1) % r:
                        self.assertEqual(v % a, 0)
                    else:
                        self.assertEqual((j+1) % r, 0)
                        gap = (r-1)*v-v//j
                        self.assertLess(0, gap)
                        self.assertEqual(gap % a, 0)
                        self.assertLess(gap, j*v)
                    self.assertLessEqual(a, j*v)
                    if v % 2:
                        self.assertTrue(2*a <= j*v or (a == v and j == 1))
                    self.assertLess(2*p, 3*v)
        # Returning from 11+1 to 3 does not give 81 dividing v.
        self.assertEqual(sum(divisors(81)), 11*11)
        self.assertEqual(12*297 % 81, 0)
        self.assertNotEqual(297 % 81, 0)
        self.assertEqual(2*297-297//11, 7*81)

    def test_even_donor(self):
        # The case r=2 really occurs at 28, with v=j=1 and zero gap.
        self.assertEqual(sum(divisors(4)), 7)
        self.assertEqual(sum(divisors(28)), 2*28)
        self.assertGreater(7**3, 3*28)

    def test_class_interval(self):
        seen = set()
        for d in range(2, 90):
            for t in range(1, 28):
                u, x = t*t, d*t
                k = (u+d-1)//d
                if not (k-1)*(d+1) <= u <= k*d-k*k:
                    continue
                b = x*x+1
                factors = powers(b)
                self.assertEqual(prime(b), any(p % d == 1 for p in factors))
                for p in range(2, x+1):
                    if b % p == 0:
                        self.assertNotEqual(p % d, 1)
                        self.assertNotEqual((b//p) % d, 1)
                seen.add((u > d, prime(b)))
        self.assertEqual(len(seen), 4)
        self.assertTrue(prime(40**2+1))
        self.assertLess(10**3, 40**2)

    def test_class_interval_outside(self):
        # The first input exceeds the upper end by one. The second
        # falls short of the lower end by one, even with k above one.
        for d, k, t, p, q in ((4, 1, 2, 5, 13), (12, 3, 5, 13, 277)):
            lower, upper = (k-1)*(d+1), k*d-k*k
            self.assertLessEqual(lower, upper)
            self.assertIn(t*t, (lower-1, upper+1))
            self.assertTrue(prime(p))
            self.assertEqual((d*t)**2+1, p*q)
            self.assertEqual((p % d, q % d), (1, 1))
            i, j = (p-1)//d, (q-1)//d
            self.assertEqual(i+j, d*(t*t-i*j))

    def test_class_family(self):
        for s in range(2, 8):
            k = s*s
            d, t = k*k+k, s**3
            self.assertEqual((k-1)*(d+1)+1, t*t)
            self.assertEqual(t*t+k*k, k*d)
            self.assertGreater(t*t, d)
            x = d*t
            b = x*x+1
            hits = [1]
            for p, a in powers(b).items():
                hits = [z*p**i for z in hits for i in range(a+1)]
            for p in hits:
                for q in hits:
                    if q > p and q % p == 0 and p % d == q % d:
                        self.assertEqual((p, q), (1, b))
        self.assertTrue(prime(160**2+1))
        self.assertEqual(powers(17408**2+1), {5: 1, 60607693: 1})
        self.assertEqual(powers(81250**2+1), {181: 1, 617: 1, 59113: 1})

    def test_power_interval_conflict(self):
        for a in (2, 4, 6, 10):
            for k in range(6):
                r = 8*2**k
                d, x = 4*r, a**r
                self.assertEqual(a**(r//2) % (2*r), 0)
                self.assertEqual(x % (4*r*r), 0)
                t = x//d
                self.assertEqual(t*t % d, 0)
                c = t*t//d
                # Below or at c the upper end is too small. At c+1
                # and beyond the lower end is too large.
                self.assertLess(c*d-c*c, t*t)
                self.assertGreater(c*(d+1), t*t)
        # The interval can fail even at a prime. A different modulus
        # for this same input passes the earlier cubic comparison.
        self.assertTrue(prime(256**2+1))
        self.assertEqual((256//32)**2 % 32, 0)
        self.assertGreater(64**3, 256**2)
        # The preceding exponent 4 can still pass at modulus 4r.
        self.assertLess((2**4//16)**2, 16)

    def test_class_family_avoidance(self):
        for m in range(9):
            s = lcm(*range(1, m+3))
            d, t = s**4+s*s, s**3
            x = d*t
            self.assertTrue(m < s < d < t*t < x)
            self.assertEqual(x % 2, 0)
            self.assertTrue(avoids(x, m))

    def test_recovered_power(self):
        for m in range(1, 501):
            u, z = sum(divisors(m)), 2*m
            v, gap = gcd(z, u), z-u
            for p in (3, 5, 7, 11, 13, 31):
                if z % p == 0:
                    continue
                a, reading = 1, 1
                for k in range(1, 6):
                    a *= p
                    reading += a
                    self.assertEqual(reading*u == z*a, a*v == u and gap >= 0 and p*gap+v == z)
                    if reading*u == z*a:
                        self.assertEqual(z % gap == 0, k == 1)
        for m, expected in ((2, 6), (4, 28), (16, 496), (64, 8128)):
            u = sum(divisors(m))
            a = u//gcd(2*m, u)
            self.assertEqual(m*a, expected)
            self.assertEqual(sum(divisors(m*a)), 2*m*a)

    def test_scaled_power_gap(self):
        # At exponent zero, m = n = 6 and p = 5 give a zero gap.
        u, z = sum(divisors(6)), 2*6
        self.assertNotEqual(z % 5, 0)
        self.assertEqual(5**0*gcd(z, u), u)
        self.assertEqual(5*(z-u)+gcd(z, u), z)
        self.assertFalse(any((z-u)*r == z for r in range(z+1)))

        # Exercise every exponent even when no perfect endpoint is known.
        # These are scaled local identities. No m with sigma(m) = u is assumed.
        for p in (3, 5, 7, 11):
            for k in range(1, 8):
                a = p**k
                reading = sum(p**i for i in range(k+1))
                for scale in (1, 2, 10):
                    u, z = a*scale, reading*scale
                    gap = z-u
                    self.assertEqual(gcd(u, z), scale)
                    self.assertEqual(p*gap+scale, z)
                    self.assertEqual(z % gap == 0, k == 1)

    def test_odd_remainder_obstructions(self):
        def readings(m):
            u = sum(divisors(m))
            v = gcd(2*m, u)
            return u, v, u//v, 2*m-u

        # The prime selected by the gap can disagree with the numerator.
        self.assertEqual(readings(45), (78, 6, 13, 12))
        self.assertEqual(7*12+6, 2*45)
        self.assertNotEqual(13*12+6, 2*45)
        # Even a pure fourth power coprime to the double is insufficient.
        self.assertEqual(readings(1249), (1250, 2, 5**4, 1248))
        self.assertEqual(gcd(5**4, 2498), 1)
        self.assertNotEqual(5*1248+2, 2498)
        # A fourth power can be present in a mixed numerator.
        self.assertEqual(readings(809), (810, 2, 3**4*5, 808))
        # Omitting the exclusion at the double would return an even endpoint.
        self.assertEqual(readings(31), (32, 2, 2**4, 30))
        self.assertEqual(2*30+2, 62)
        self.assertEqual(31*16, 496)
        self.assertEqual(sum(divisors(496)), 992)

    def test_two_factor_cutoffs(self):
        for x in range(2, 322, 2):
            b = x*x+1
            # For even x, recover all unordered nonunit pairs from offsets.
            def witness(t):
                square = t*(2*x+t)-1
                if square < 0:
                    return False
                y = isqrt(square)
                return y*y == square and y+1 < x+t

            factors = [p for p in range(2, x+1) if b % p == 0]
            offsets = {(p+b//p)//2-x for p in factors}
            for p in factors:
                t = (p+b//p)//2-x
                self.assertEqual((x-p)**2+1, 2*t*p)
                self.assertTrue(witness(t))
            self.assertEqual({t for t in range(x//4+1) if witness(t)},
                             {t for t in offsets if t <= x//4})
            self.assertEqual(not any(p <= x//2 for p in factors) and
                             not any(witness(t) for t in range(x//4+1)), prime(b))
            for m in range(1, x+1):
                k = ((x-m)**2)//(2*m)
                self.assertLessEqual((x-m)**2+1, 2*m*(k+1))
                self.assertEqual(not any(p <= m for p in factors) and
                                 not any(t <= k for t in offsets), prime(b))
        # The unit pair appears even at a prime value.
        self.assertEqual((4+5-8, 4+5+8), (1, 17))
        self.assertEqual(5*(2*4+5)-1, 8**2)
        self.assertTrue(prime(4**2+1))
        self.assertEqual(8+1, 4+5)

    def test_blocked_progressions(self):
        for modulus, residue in ((1, 0), (2, 0), (5, 2), (7, 5)):
            x, m = residue, modulus
            blocks = []
            for g in range(6):
                b = 4*m-1
                self.assertEqual(gcd(m, b), 1)
                x += m*((-2*(2*x+g)) % b)
                m *= b
                blocks.append(b)
                for y in (x, x+m, x+2*m):
                    self.assertEqual(y % modulus, residue)
                    for t, divisor in enumerate(blocks):
                        self.assertEqual(divisor % 4, 3)
                        self.assertEqual((2*y+t) % divisor, 0)

    def test_fixed_exclusions_together(self):
        def turn(n):
            return any((y*y+1) % n == 0 for y in range(n))

        self.assertTrue(avoids(80, 8))
        self.assertTrue(all(not turn(160+t) for t in range(9)))
        self.assertEqual(80**2+1, 37*173)
        self.assertEqual((37+173)//2-80, 25)
        self.assertEqual(68**2+1, 25*(160+25))
        self.assertGreater((80-8)**2+1, 2*8*(8+1))
        # Excluding all roots is stronger than excluding the specified square.
        self.assertTrue(prime(6**2+1))
        self.assertTrue(turn(2*6+1))
        self.assertNotEqual(isqrt(12)**2, 12)

    def test_whole_cofactor(self):
        for x in range(2, 1400, 2):
            b = x*x + 1
            p = max(powers(b))
            if p <= x:
                continue
            q = b//p
            y = x % q
            if y % 2:
                y = q - y
            self.assertLess(y, q)
            self.assertLess(y, x)
            self.assertEqual(gcd(b, y*y + 1), q)
        # Five occurs twice. The same earlier reading supplies both copies.
        self.assertEqual(32**2 + 1, 41*25)
        self.assertEqual(gcd(32**2 + 1, 18**2 + 1), 25)
        self.assertEqual(gcd(32**2 + 1, 2**2 + 1), 5)

    def test_three_earlier_readings(self):
        for x in range(2, 600, 2):
            b = x*x + 1
            common = {gcd(b, j*j + 1) for j in range(0, x, 2)}
            covered = any(u*v*w % b == 0 for u in common for v in common for w in common)
            self.assertEqual(covered, max(powers(b)) <= x, x)
        # Two earlier readings need not suffice even with repetition.
        b = 38**2 + 1
        common = {gcd(b, j*j + 1) for j in range(0, 38, 2)}
        self.assertEqual(common, {1, 5, 17})
        self.assertFalse(any(u*v % b == 0 for u in common for v in common))
        self.assertEqual(b, (2**2 + 1)*(4**2 + 1)**2)

    def test_fourth_power_arithmetic(self):
        # Check the local identities separately, without assuming
        # that a perfect endpoint exists or that these cases exhaust it.
        for a in range(100):
            p = 3*a + 1
            self.assertEqual(p*p + p + 1, 3*(3*a*a + 3*a + 1))
            self.assertNotEqual((p*p + p + 1) % 9, 0)
        self.assertEqual(powers(sum(divisors(3**2))), {13: 1})
        self.assertEqual(powers(sum(divisors(13))), {2: 1, 7: 1})
        self.assertEqual(powers(sum(divisors(13**2))), {3: 1, 61: 1})
        self.assertEqual(powers(sum(divisors(61**2))), {3: 1, 13: 1, 97: 1})
        self.assertEqual(powers(sum(divisors(97))), {2: 1, 7: 2})

    def test_independent_contributions(self):
        # A single square supplies one three. Reusing its reading is invalid.
        self.assertEqual(sum(divisors(7**2)) % 9, 3)
        # With distinct sources the threes really multiply.
        for q, bases, expected in ((97, (3, 13, 61), 2), (97, (3, 13, 61, 7), 3)):
            n, sigma = q, q+1
            for p in bases:
                n *= p**2
                sigma *= sum(divisors(p**2))
            self.assertEqual(powers(sigma)[3], expected)
            self.assertEqual(powers(2*n)[3], 2)
            self.assertNotEqual(sigma, 2*n)
            # 97+1 forces seven. Restoring seven supplies a third three.
            self.assertEqual(n % 7 == 0, expected == 3)
            self.assertEqual(sigma % 7, 0)

    def test_square_donations(self):
        for x in range(1, 150):
            u = x*(x + 1) + 1
            self.assertEqual(u % 3 == 0, x % 3 == 1)
            self.assertTrue(all(q == 3 or q % 3 == 1 for q in powers(u)))
            if prime(x):
                self.assertEqual(u, sum(divisors(x*x)))
                for q in powers(u):
                    self.assertTrue(q == 3 or (q*q + q + 1) % 3 == 0)
        # The exponent of the receiving prime matters.
        self.assertEqual(sum(divisors(9)), 13)
        self.assertNotEqual(sum(divisors(13)) % 3, 0)
        self.assertEqual(sum(divisors(169)) % 3, 0)

    def test_square_complement_needs_perfection(self):
        # Even four distinct primes and the special shape alone
        # do not imply either alternative of the new obstruction.
        m = (7*11*13)**2
        n = 5*m
        self.assertTrue(n % 9)
        self.assertEqual(powers(n), {5: 1, 7: 2, 11: 2, 13: 2})
        self.assertNotEqual(6*57*133*183, 2*n)
        self.assertEqual(gcd(m, 57*133*183), 7)
        self.assertEqual(gcd(7**2, sum(divisors(7**2))), 1)

    def test_shared_divisor_product(self):
        for x in range(0, 100, 2):
            for g in divisors(x*x + 1):
                for h in range(0, 45):
                    self.assertEqual(((x + 2*h)**2 + 1) % g == 0, h*(x + h) % g == 0)
        # A composite divisor can split across both factors.
        self.assertEqual(8**2 + 1, 5*13)
        self.assertEqual(18**2 + 1, 5*65)
        self.assertTrue(5 % 65 and 13 % 65)

    def test_two_reflections(self):
        for y in range(2, 300, 2):
            for p in powers(y*y + 1):
                if p <= y:
                    continue
                q = (y*y + 1)//p
                h, r = y - q, p - y
                k = r - h
                self.assertEqual(h*h + 1, q*k)
                self.assertEqual(r*r + 1, p*k)
                self.assertEqual(k % 4, 2)
                self.assertTrue(k == 2 or k >= 10)
                self.assertLessEqual(2*y, (h + 1)**2)
                if p % 5 == 4:
                    self.assertGreater(q, 1)
                    self.assertGreaterEqual(k, 10)
        # Both endpoints are attained.
        self.assertEqual(5 + 1 - 2*2, 2)
        self.assertEqual(29 + 5 - 2*12, 10)

    def test_consecutive_predecessor(self):
        for x in range(1, 350):
            s = x*(x+1) - 1
            self.assertEqual(s % 5 == 0, x % 5 == 2)
            self.assertTrue(all(p == 5 or p % 5 in (1, 4) for p in powers(s)))
        for n in range(2, 103, 5):
            b = n*n + 1
            s = b*(b + 1) - 1
            self.assertEqual((n*(b + 1))**2 + 1, b*s)
            self.assertEqual(s % 5, 4)
            self.assertTrue(any(p % 5 == 4 for p in powers(s)))

    def test_only_part_of_first_norm(self):
        y, x = 12, 360
        s, b = y*y + 1, x*x + 1
        self.assertEqual(powers(s), {5: 1, 29: 1})
        self.assertEqual(powers(b), {29: 1, 41: 1, 109: 1})
        self.assertTrue(all(p < x for p in powers(b)))
        self.assertEqual(gcd(b, s), 29)
        self.assertTrue(all(gcd(b, j*j + 1) == 1 for j in range(0, y, 2)))
        self.assertEqual(gcd(b, 5), 1)
        self.assertTrue(b % s)
        # At x=800 even a second copy of 29 leaves out 5.
        self.assertEqual(powers(800**2 + 1), {29: 2, 761: 1})
        self.assertEqual(gcd(800**2 + 1, s), 29)

    def test_coprime_sums_and_full_exponent(self):
        totals = [0] + [sum(divisors(n)) for n in range(1, 1025)]
        for a in range(1, 33):
            for b in range(1, 33):
                if gcd(a, b) == 1:
                    self.assertEqual(totals[a*b], totals[a]*totals[b])
        self.assertNotEqual(totals[9], totals[3]**2)
        for n in (6, 28, 496, 8128):
            for a in divisors(n):
                b = n//a
                if gcd(a, b) != 1:
                    continue
                u, v = sum(divisors(a)), sum(divisors(b))
                for q, j in powers(n).items():
                    if q != 2:
                        self.assertEqual(v % (q**j) == 0, u % q != 0)
        # The equation at n matters even with coprime factors.
        self.assertEqual(gcd(3, 5), 1)
        self.assertTrue(sum(divisors(5)) % 5 and sum(divisors(3)) % 5)

    def test_chain_lengths_and_odd_prime_length(self):
        for p in filter(prime, range(2, 100)):
            sums = [sum(p**i for i in range(k+1)) for k in range(25)]
            for j, total in enumerate(sums, 1):
                for r in range(j, len(sums)+1, j):
                    self.assertEqual(sums[r-1] % total, 0)
                for q in powers(p+1):
                    if q != 2:
                        self.assertEqual(total % q == 0, j % 2 == 0)
                for q in powers(p-1):
                    x, rem = divmod(total-j, p-1)
                    self.assertEqual(rem, 0)
                    self.assertEqual((2*x - (j-1)*j) % q, 0)
                    if j == q and q != 2:
                        self.assertEqual(total % (q*q), q)
        self.assertEqual((1+3) % 4, 0)  # Dropping oddness can give a second copy.

    def test_exceptional_five(self):
        for p in filter(prime, range(2, 300)):
            short = sum(p**i for i in range(5))
            self.assertNotEqual(short % 3, 0)
            self.assertNotEqual(short, 5)
            for k in range(0, 42, 2):
                total = sum(p**i for i in range(k+1))
                self.assertEqual(total % 5 == 0, p % 5 == 1 and (k+1) % 5 == 0)
                if total % 5 == 0:
                    self.assertEqual(total % short, 0)
                    self.assertEqual(short % 25, 5)
                    self.assertGreater(short//5, 1)
                    self.assertEqual(gcd(short//5, 3*5*p), 1)
        self.assertEqual(powers(16105), {5: 1, 3221: 1})
        n = 3**2 * 5 * 11**4
        self.assertEqual(13*6*16105, 1256190)
        self.assertNotEqual(n % 3221, 0)
        self.assertEqual((1+13) % 7, 0)

    def test_three_pass_thresholds(self):
        for m, a in ((4, 16), (6, 8)):
            self.assertEqual(4*m, (m-3)*a)
            self.assertLess(3*(m+1)*(a+1), 4*m*a)
        for p, q, r in ((3, 5, 17), (3, 7, 13), (3, 5, 13), (3, 5, 7)):
            for n in (p*q*r, p*p*q*r, p*q*q*r*r, p*q*r*19):
                hits = set(divisors(n))
                for z in (p, q, r):
                    old = hits
                    removed = {x for x in hits if n % (z*x) == 0}
                    self.assertTrue({z*x for x in removed} <= old)
                    self.assertLessEqual(z*sum(removed), sum(old))
                    hits = hits - removed
                self.assertEqual(sum(hits) > n, 19 in powers(n))
                if r == 17 or q == 7:
                    self.assertFalse(sum(hits) <= n and sum(divisors(n)) >= 2*n)
        self.assertGreater(3*5*13, 2*2*4*12)  # Size alone leaves this triple.
        self.assertNotEqual((3*5*13) % 7, 0)

    def test_next_even_hit(self):
        for p in filter(prime, range(3, 600)):
            roots = [x for x in range(2, 2*p, 2) if (x*x+1) % p == 0]
            if roots:
                y, x = roots
                self.assertLess(y, p)
                self.assertEqual(x, 2*p-y)
                self.assertGreaterEqual((p-y-1)**2, 2*y)
        self.assertEqual(2*5 - 2, 8)
        self.assertEqual(2*13 - 8, 18)

    def test_history_window(self):
        for m in range(130):
            for u in (0, isqrt(2*m)):
                for x in range(m+1, m+2*(u+2)+1):
                    if x % 2:
                        continue
                    clear = all(gcd(x*x+1, y*y+1) == 1 for y in range(2, m+1, 2))
                    self.assertEqual(clear, prime(x*x+1))
        self.assertEqual(30+2*(isqrt(60)+2), 48)
        self.assertTrue(all(gcd(2501, y*y+1) == 1 for y in range(2, 31, 2)))
        self.assertEqual(gcd(2501, 32**2+1), 41)
        self.assertEqual(2501, 41*61)

    def test_ten_window(self):
        def clear(x, m):
            return all(gcd(x*x+1, y*y+1) == 1 for y in range(2, m+1, 2))

        for m in range(260):
            u = isqrt(10*m)
            for x in range(max(4, m+1), min(2*m, m+2*(u+6))+1):
                if x % 2 == 0:
                    self.assertEqual(prime(x*x+1), isqrt(2*x)**2 != 2*x and clear(x, m))
        self.assertEqual(100+2*(isqrt(1000)+6), 174)
        # Neither the square exclusion nor the earlier readings can be omitted.
        self.assertTrue(clear(50, 30))
        self.assertEqual(2*50, 10**2)
        self.assertFalse(prime(50**2+1))
        self.assertFalse(clear(34, 30))
        self.assertNotEqual(isqrt(2*34)**2, 2*34)
        self.assertFalse(prime(34**2+1))
        # Dropping x ≤ 2m would allow the same composite at m = 7.
        self.assertTrue(clear(34, 7))
        self.assertLessEqual(34, 7+2*(isqrt(70)+6))
        self.assertEqual(34**2+1, 13*89)
        # The prime at x=2 needs the strict lower bound.
        self.assertEqual(2*2, 2**2)
        self.assertTrue(prime(2**2+1))
        # One step above the endpoint a multiplier of ten can escape both tests.
        self.assertEqual(227+2*(isqrt(10*227)+6), 333)
        self.assertTrue(clear(334, 227))
        self.assertNotEqual(isqrt(668)**2, 668)
        self.assertEqual(334**2+1, 281*397)
        self.assertEqual(gcd(334**2+1, 228**2+1), 281)
        self.assertEqual(53**2+1, 10*281)

    def test_prescribe_first_even_input(self):
        for y, p in ((2, 5), (8, 13), (10, 101), (32, 41)):
            self.assertGreater(p, y)
            self.assertEqual((y*y+1) % p, 0)
            # Solve the same two conditions with an explicit finite product.
            cutoff = y*y+1
            product = 1
            for q in filter(prime, range(2, cutoff+1)):
                if q != p:
                    product *= q
            u = next(j*product for j in range(1, p+1) if (2*j*product-y) % p == 0)
            x = 2*(2*u*u+u)**2
            b = x*x+1
            self.assertGreater(x, cutoff)
            self.assertEqual(gcd(b, y*y+1), p)
            self.assertTrue(all(gcd(b, i*i+1) == 1 for i in range(2, y, 2)))
            self.assertEqual(b % (y*y+1) == 0, p == y*y+1)
            self.assertTrue(all(b % q != 0 for q in filter(prime, range(2, cutoff+1)) if q != p))

    def test_prime_sources(self):
        for n in range(1, 1001):
            total = sum(divisors(n))
            supply = set()
            for p, k in powers(n).items():
                s = sum(p**i for i in range(k+1))
                self.assertEqual((p-1)*s + 1, p**(k+1))
                self.assertNotEqual(s % p, 0)
                supply.update(powers(s))
                for q in powers(s):
                    if k % 2 == 0:
                        y = p**(k//2+1)
                        self.assertEqual((y*y-p) % q, 0)
            self.assertEqual(supply, set(powers(total)), n)
            if total == 2*n:
                self.assertEqual(supply - {2}, set(powers(n)) - {2})
        self.assertEqual(sum(divisors(3**2)), 13)
        self.assertNotEqual(sum(divisors(3**3)) % 13, 0)

    def test_power_hit(self):
        for p in filter(prime, range(2, 70)):
            for k in range(13):
                s = sum(p**i for i in range(k+1))
                for q in filter(prime, range(2, 70)):
                    self.assertEqual(p**(k+1) % q == 1, p % q == 1 or s % q == 0)
                    if p % q == 1:
                        self.assertEqual(s % q == 0, (k+1) % q == 0)
        self.assertEqual(7**2 % 3, 1)
        self.assertNotEqual((7+1) % 3, 0)
        # A composite modulus can divide the product but neither factor.
        self.assertEqual(3**2 % 8, 1)
        self.assertTrue((3-1) % 8 and (3+1) % 8)

    def test_turn_hit(self):
        for p in filter(prime, range(2, 200)):
            for q in powers(p*p+1):
                if q == 2:
                    continue
                for k in range(17):
                    s = sum(p**i for i in range(k+1))
                    self.assertEqual(s % q == 0, (k+1) % 4 == 0, (p, q, k))
                    if p % 2 == 1 and s % q == 0:
                        self.assertEqual(s % 4, 0)
        self.assertEqual(sum(divisors(3)) % 2, 0)  # q must be odd
        self.assertEqual(sum(divisors(2**3)), 15)  # four in the sum needs odd p
        self.assertEqual(sum(divisors(3**3)), 40)
        self.assertEqual(sum(divisors(3**2 * 5 * 7**2)) % 5, 1)
        # Passing the test for one pair does not force perfection.
        self.assertEqual(sum(divisors(11**4)), 16105)
        self.assertNotEqual(13 * 6 * 16105, 2 * 3**2 * 5 * 11**4)

    @staticmethod
    def folded(u):
        t = 2*u*u + u
        x = 2*t*t
        return x, (x - 2*t + 1, t + u + 1, 4*u*u + 1)

    def test_three_factors(self):
        for u in range(1, 1001):
            x, (a, b, c) = self.folded(u)
            self.assertEqual(x % (2*u), 0)
            self.assertEqual(a*b*c, x*x+1)
            self.assertTrue(all(1 < z <= x for z in (a, b, c)))
        self.assertEqual(self.folded(1), (18, (13, 5, 5)))
        self.assertEqual(self.folded(2), (200, (181, 13, 17)))

    def test_prescribed_prime_hits(self):
        for y in range(0, 26, 2):
            r = y*y + 1
            v = 1
            for cutoff in range(0, 35):
                if cutoff and gcd(cutoff, r) == 1:
                    v *= cutoff
                k = (y//2 * pow(v, -1, r)) % r if r > 1 else 0
                u = v*k + (cutoff+1)*v*r
                x, (a, b, c) = self.folded(u)
                self.assertGreater(x, max(cutoff, y))
                self.assertEqual(c % r, 0)
                self.assertEqual(x*x+1, a*b*c)
                self.assertTrue(all(1 < z <= x for z in (a, b, c)))
                for p in filter(prime, range(2, cutoff+1)):
                    self.assertEqual((x*x+1) % p == 0, r % p == 0)
                if 1 < r <= cutoff:
                    self.assertEqual(prime(r), all(gcd(x*x+1, t*t+1) == 1 for t in range(2, y, 2)))

    def test_first_shared_prime(self):
        for b in range(401):
            y = next((t for t in range(0, 252, 2) if gcd(b, t*t+1) > 1), None)
            if y is None:
                continue
            r = y*y+1
            p = gcd(b, r)
            q = r // p
            self.assertTrue(prime(p))
            self.assertGreater(p, y)
            self.assertLessEqual(q, y)
            self.assertEqual(gcd(q, b), 1)
            self.assertEqual(prime(r), b % r == 0)
        for u, first, p, q in ((1, 2, 5, 1), (2, 4, 17, 1), (5, 8, 13, 5), (25, 32, 41, 25)):
            x, _ = self.folded(u)
            b = x*x + 1
            y = next(t for t in range(0, 2*u+1, 2) if gcd(b, t*t+1) > 1)
            self.assertEqual((y, gcd(b, y*y+1), (y*y+1)//p), (first, p, q))
        # Without the first-occurrence condition the gcd can be composite.
        self.assertEqual(gcd(18**2+1, 8**2+1), 65)

    def test_one_factor_of_two(self):
        for n in range(1, 3001, 2):
            s = sum(divisors(n))
            odd = [(p, k) for p, k in powers(n).items() if k % 2]
            self.assertEqual(s % 2 == 1, isqrt(n)**2 == n, n)
            shape = len(odd) == 1 and all(p % 4 == k % 4 == 1 for p, k in odd)
            self.assertEqual(s % 4 == 2, shape, n)
            if shape:
                [(p, k)] = odd
                m = n // p**k
                self.assertNotEqual(m % p, 0)
                self.assertEqual(isqrt(m)**2, m)
                self.assertEqual(sum(divisors(m)) % 2, 1)
        # Wrong prime class, wrong exponent class and two odd exponents.
        for n in (3, 5**3, 5*13):
            self.assertEqual(sum(divisors(n)) % 4, 0)
        self.assertEqual(sum(divisors(5**5)) % 4, 2)
        # The odd endpoint hypothesis is needed for the square criterion.
        self.assertEqual(sum(divisors(2)), 3)

    def test_shared_multiplier(self):
        for n in range(1, 1001):
            for p, k in powers(n).items():
                a = p**k
                b = sum(divisors(a))
                if b % 2:
                    continue
                m, r = n // a, b // 2
                u = sum(divisors(m))
                self.assertEqual(sum(divisors(n)) == 2*n,
                                 u % a == 0 and r*(u // a) == m, (n, p))
        # 28 = 7 * 4 gives the same multiplier on both sides.
        self.assertEqual(sum(divisors(7)), 2*4)
        self.assertEqual(sum(divisors(4)), 7)
        # 5733 = 13 * 21² has two integer quotients, but they disagree.
        a, m = 13, 21**2
        r, u = sum(divisors(a)) // 2, sum(divisors(m))
        self.assertEqual(divmod(u, a), (57, 0))
        self.assertEqual(divmod(m, r), (63, 0))
        self.assertEqual(sum(divisors(a*m)), 10374)
        self.assertNotEqual(sum(divisors(a*m)), 2*a*m)
        # Each separate division can also fail on its own.
        self.assertEqual((sum(divisors(9)) % 5, 9 % 3), (3, 0))
        self.assertEqual((sum(divisors(9)) % 13, 9 % 7), (0, 2))

    def test_prime_limit(self):
        for n in range(1, 1201):
            if len(powers(n)) >= 2:
                self.assertFalse(prime(sum(divisors(n))), n)
        # Even perfect endpoints need not obey the odd bound.
        self.assertEqual(sum(divisors(28)), 56)
        self.assertGreater(7, 28 // 7)
        # Satisfying the size and prime-count conditions still leaves a gap.
        self.assertTrue(all(p <= 105 // p for p in powers(105)))
        self.assertLess(sum(divisors(105)), 210)

    def test_even_roots(self):
        for p in filter(prime, range(3, 1201)):
            roots = [x for x in range(p) if (x*x + 1) % p == 0]
            even = [x for x in roots if x % 2 == 0]
            self.assertEqual(len(even), int(p % 4 == 1), p)
            if even:
                [x] = even
                self.assertEqual(sorted([x, p - x]), roots)
                # Check both choices after multiple complete gaps.
                for r in roots:
                    y = (r + 3*p) % p
                    self.assertEqual(y if y % 2 == 0 else p - y, x)
        # Dropping parity gives two roots. Dropping the cutoff admits x+2p.
        self.assertEqual([x for x in range(13) if (x*x+1) % 13 == 0], [5, 8])
        self.assertEqual((34**2 + 1) % 13, 0)

    def test_large_prime(self):
        for x in range(2, 701, 2):
            b = x*x + 1
            outside = [p for p in powers(b) if p > x]
            self.assertLessEqual(len(outside), 1)
            if outside:
                [p] = outside
                q = b // p
                self.assertLessEqual(q, x)
                self.assertNotEqual(q % p, 0)
                self.assertEqual(prime(b), q == 1)
                if x <= 100:
                    self.assertNotEqual(sum(divisors(b)), 2*b)
        self.assertEqual(powers(8**2 + 1), {5: 1, 13: 1})
        self.assertEqual(powers(10**2 + 1), {101: 1})
        self.assertFalse(any(p > 18 for p in powers(18**2 + 1)))

    def test_earlier_even_norms(self):
        previous = []
        for x in range(2, 1001, 2):
            b = x*x + 1
            factors = powers(b)
            shared = {p for p in factors if any(a % p == 0 for a in previous)}
            self.assertEqual(shared, {p for p in factors if p <= x}, x)
            self.assertEqual(prime(b), all(gcd(a, b) == 1 for a in previous), x)
            for p in factors.keys() - shared:
                self.assertEqual(set(powers(b // p)), shared, x)
            previous.append(b)

    def test_earlier_boundaries(self):
        # At the origin every earlier comparison is vacuous.
        self.assertFalse(prime(0**2 + 1))
        self.assertTrue(prime(2**2 + 1))
        self.assertNotEqual(gcd(5, 5), 1)  # including the endpoint would reject 5
        # A prime above the input can occur across opposite parities.
        self.assertEqual(gcd(3**2 + 1, 2**2 + 1), 5)
        self.assertEqual(gcd(8**2 + 1, 5**2 + 1), 13)
        # Primality of the repeated divisor matters, as does the full earlier list.
        self.assertEqual(gcd(18**2 + 1, 8**2 + 1), 65)
        self.assertEqual(gcd(18**2 + 1, 16**2 + 1), 1)
        self.assertEqual(gcd(8**2 + 1, 2**2 + 1), 5)
        self.assertFalse(prime(8**2 + 1))

    def test_scan(self):
        for n in range(1, 501, 2):
            count = total = 0
            for d in range(1, n + 1):
                if n % d == 0:
                    count += 1
                    total += d
                self.assertEqual(count % 2, total % 2)
        self.assertNotEqual(sum(divisors(2)) % 2, len(divisors(2)) % 2)

    def test_perfect(self):
        for n in (6, 28, 496):
            hits = divisors(n)
            self.assertEqual(sum(hits), 2*n)
            primes = [p for p in hits if prime(p)]
            self.assertGreaterEqual(len(primes), 2)
        # Even divisor count and two distinct prime divisors are insufficient.
        self.assertEqual(divisors(15), [1, 3, 5, 15])
        self.assertNotEqual(sum(divisors(15)), 2*15)
        hits = divisors(105)
        self.assertEqual([d for d in hits if prime(d)], [3, 5, 7])
        self.assertEqual((len(hits), sum(hits)), (8, 192))
        self.assertLess(sum(hits), 2*105)

    def test_prime_square(self):
        for x in range(1, 401):
            self.assertEqual(avoids(x, x), prime(x*x + 1))
            if x % 2:
                self.assertEqual(prime(x*x + 1), x == 1)
        self.assertTrue(avoids(0, 0))
        self.assertFalse(prime(0*0 + 1))

    def test_two_pass_divisor_chains(self):
        def retain(rows, p, n):
            removed = [d for d in sorted(rows) if n % (p*d) == 0]
            targets = [p*d for d in removed]
            self.assertEqual(targets, sorted(set(targets)))
            self.assertTrue(set(targets) <= rows)
            self.assertLessEqual(p * sum(removed), sum(rows))
            return rows.difference(removed)

        for n in range(1, 1001, 2):
            hits = set(divisors(n))
            primes = sorted(d for d in hits if prime(d))
            for j, p in enumerate(primes):
                for q in primes[j+1:]:
                    first = retain(hits, p, n)
                    last = retain(first, q, n)
                    self.assertEqual(last, retain(retain(hits, q, n), p, n))
                    self.assertGreaterEqual(15 * sum(last), 8 * sum(hits))
                    self.assertEqual(last == {n}, len(primes) == 2)
                    for d in last - {n}:
                        self.assertTrue(any(n % (r*d) == 0 for r in primes if r not in (p, q)))
        # A target still on the q-chain cannot have a new p-edge.
        self.assertEqual(retain(set(divisors(45)), 3, 45), {9, 45})
        self.assertEqual(retain(retain(set(divisors(315)), 3, 315), 5, 315), {45, 315})
        hits = set(divisors(28))
        self.assertGreater(3 * sum(hits - retain(hits, 2, 28)), sum(hits))

    def test_full_prime_power(self):
        for n in range(1, 501):
            hits = divisors(n)
            for p in filter(prime, hits):
                power = p
                while n % (power * p) == 0:
                    power *= p
                m = n // power
                bottom = divisors(m)
                self.assertEqual([d for d in hits if d % p], bottom)
                self.assertEqual([d for d in hits if d % p == 0],
                                 [p*d for d in divisors(n // p)])
                self.assertEqual(sum(hits), sum(bottom) + p * sum(divisors(n // p)))
                self.assertEqual(sum(hits), sum(bottom) * sum(divisors(power)))
                self.assertNotEqual(sum(divisors(power)) % p, 0)
                if sum(hits) == 2*n:
                    self.assertEqual(sum(bottom) % power, 0)
        # Removing just one copy of 2 from 12 leaves another 2 in 6.
        self.assertNotEqual(sum(divisors(12)), sum(divisors(2)) * sum(divisors(6)))

    def test_short_window(self):
        for x in range(3, 501):
            b = x*x + 1
            first = next((p for p in range(2, x + 1) if b % p == 0), x + 1)
            for p in range(2, x + 1):
                if b % p == 0 and prime(p) and b % 2:
                    y = x - p
                    self.assertEqual((y*y + 1) % (2*p), 0)
                    self.assertGreaterEqual(y*y + 1, 2*p)
            expected = prime(b)
            for m in range(2, x):
                u = x - m - 1
                if u*u <= 2*m:
                    self.assertEqual(first > m, expected, (x, m))
        # Extending u² ≤ 2m to u² ≤ 2m + 1 fails at x=8, m=4.
        self.assertEqual((8 - 4 - 1)**2, 2*4 + 1)
        self.assertTrue(avoids(8, 4))
        self.assertFalse(avoids(8, 5))
        # Dropping m ≥ 2 also fails, already at x=3.
        self.assertTrue(avoids(3, 1))
        self.assertFalse(prime(3**2 + 1))

    def test_common_multiple_gap(self):
        for m in range(2, 101):
            for k in range(1, 11):
                x = k*m*(m+1)
                self.assertGreater((x - m - 1)**2, 2*m)
        # Being too far away for this test is compatible with either outcome.
        self.assertTrue(avoids(6, 2))
        self.assertTrue(prime(6**2 + 1))
        self.assertTrue(avoids(12, 3))
        self.assertFalse(prime(12**2 + 1))

    def test_cutoff(self):
        # 12 is a multiple of every count from 1 through 4.
        self.assertTrue(avoids(12, 3))
        self.assertEqual(12**2 + 1, 5*29)
        self.assertFalse(avoids(12, 12))
        self.assertTrue(avoids(10, 10))

    def test_return_order(self):
        for r in (3, 5, 7):
            for t in (r, 2*r, r*r):
                for u in (1, r-1, r+1):
                    for k in range(5):
                        b = r**k
                        returns = [n for n in range(2*b+1) if pow(1+t*u, n, t*b) == 1]
                        self.assertEqual(returns, [0, b, 2*b], (r, t, u, k))
        # Each omitted hypothesis permits an early return.
        for r, t, u, k, n in ((2, 2, 1, 2, 2), (3, 3, 3, 1, 1), (3, 1, 1, 1, 2)):
            self.assertEqual(pow(1+t*u, n, t*r**k), 1)
            self.assertNotEqual(n % r**k, 0)

    def test_square_length(self):
        # Exercise the local return tests without assuming an odd perfect count.
        for y in range(1, 42, 2):
            m = y*y
            factors = powers(m)
            for length in range(1, m+1):
                returns = all(pow(1+r, length, r**e) == 1 for r, e in factors.items())
                if returns:
                    self.assertEqual(length**2 % m, 0, (m, length))
        # A nonsquare can pass every local return while missing the square.
        self.assertTrue(all(pow(1+r, 3, r**e) == 1 for r, e in powers(45).items()))
        self.assertNotEqual(3**2 % 45, 0)
        # An even square can satisfy both sum equations and fail the length test.
        self.assertEqual((sum(divisors(16)), sum(divisors(31))), (31, 2*16))
        self.assertNotEqual((1+1)**2 % 16, 0)
        # The two equations are independent even for an odd square.
        self.assertEqual((sum(divisors(9)), sum(divisors(13)), sum(divisors(17))), (13, 14, 18))
        self.assertNotEqual((1+1)**2 % 9, 0)

    def test_power_limit_and_history(self):
        for p in (5, 13, 17, 29):
            for k in range(2, 12):
                self.assertLess(2*(k+1)**2, p**k)
        # The full power bound requires oddness.
        self.assertEqual(sum(divisors(28)), 2*28)
        self.assertGreater(7**2, 28)
        first = {}
        for x in range(2, 1001, 2):
            n = x*x+1
            for p, e in powers(n).items():
                for k in range(1, e+1):
                    q = p**k
                    self.assertEqual(q*q < n, q <= x)
                    if q <= x:
                        self.assertIn(q, first)
                        self.assertLess(first[q], q)
                        self.assertEqual((first[q]**2+1) % q, 0)
                    first.setdefault(q, x)
        # At 18 both primes have appeared, but their full powers have not.
        self.assertEqual(powers(18**2+1), {5: 2, 13: 1})
        self.assertEqual((first[5], first[13], first[25]), (2, 8, 18))
        # Having every full power below the input still allows imperfection.
        self.assertEqual(powers(132**2+1), {5: 2, 17: 1, 41: 1})
        self.assertNotEqual(sum(divisors(132**2+1)), 2*(132**2+1))

    def test_third_sieve(self):
        def tests(m, u):
            x = m+2*u
            k = u*u // (2*(m+u))
            self.assertLessEqual(u*u+1, 2*(m+u)*(k+1))
            clear = all(gcd(x*x+1, y*y+1) == 1 for y in range(0, m+1, 2))
            offsets = []
            for t in range(1, k+1):
                square = t*(2*x+t)-1
                y = isqrt(square)
                if y*y == square and y+1 < x+t:
                    offsets.append(t)
            return clear, offsets

        for m in range(2, 142, 2):
            for u in range(1, m+1):
                x = m+2*u
                clear, offsets = tests(m, u)
                if clear:
                    self.assertGreater(min(powers(x*x+1)), m+u)
                self.assertEqual(clear and not offsets, prime(x*x+1), (m, u))
        # The last offset is necessary at 50. Earlier hits alone reject 8.
        self.assertEqual(tests(30, 10), (True, [1]))
        self.assertEqual(tests(4, 2), (False, []))
        # Extending to u > m lets a composite through both tests.
        self.assertEqual(tests(6, 14), (True, []))
        self.assertEqual(34**2+1, 13*89)

    def test_lower_root_and_lift_gap(self):
        for p in filter(prime, range(5, 150, 4)):
            q = p*p
            roots = [z for z in range(q) if (z*z+1) % q == 0]
            self.assertEqual(len(roots), 2)
            z, other = roots
            self.assertEqual(other, q-z)
            self.assertLess(2*z, q)
            self.assertEqual(z % (p+2) == 0, isqrt(p-1)**2 == p-1, p)
            if z % (p+2) == 0:
                self.assertEqual((2*(z//(p+2)))**2+1, p)
            for h in range(p+1):
                x, lifted = 2*h, (p+2)*h
                self.assertEqual(lifted**2+1, x*x+1+p*x*x+(p*h)**2)
                self.assertEqual((lifted**2+1) % q, (x*x+1+p*x*x) % q)

    def test_loose_root(self):
        for p, lower in ((5, 7), (13, 70), (17, 38)):
            q = p*p
            self.assertEqual((lower**2+1) % q, 0)
            stride = 1
            for r in filter(prime, range(2, p)):
                stride *= r
            # Match the lower root while prescribing every smaller prime in h.
            for bound in (q, q*q):
                start = bound//stride+1
                h = next(stride*i for i in range(start, start+q)
                         if (p+2)*stride*i % q == lower)
                self.assertGreater(h, bound)
                self.assertTrue(all(h % r == 0 for r in filter(prime, range(2, p))))
                self.assertEqual((((p+2)*h)**2+1) % q, 0)
                self.assertEqual(((2*h)**2+1) % p, 0)
        # At 13 divisibility by 15 first fails for 70 and then holds for 915.
        self.assertNotEqual(70 % 15, 0)
        self.assertEqual(70+5*169, 15*61)
        self.assertEqual((2*61)**2+1, 5*13*229)


    def test_square_cycle(self):
        # Either divisibility can hold without the other. Both tests concern the same powers.
        self.assertEqual((sum(divisors(9)), sum(divisors(13)), sum(divisors(17))), (13, 14, 18))
        self.assertEqual(13 % sum(divisors(9)), 0)
        self.assertNotEqual(sum(divisors(13)) % 9, 0)
        self.assertNotEqual(17 % sum(divisors(9)), 0)
        self.assertEqual(sum(divisors(17)) % 9, 0)
        # With p=13 and k=8 both divisibilities hold for the same square.
        self.assertEqual(13**8 % sum(divisors(9)), 0)
        self.assertEqual(sum(13**i for i in range(9)) % 9, 0)
        self.assertEqual((8+1)**2 % 9, 0)
        self.assertEqual(sum(divisors(9)), 13)
        self.assertEqual(pow(13, 3, 9), 1)
        self.assertNotEqual(pow(13, 2, 9), 1)
        self.assertEqual((3*3) % 9, 0)

    def test_factor_at_half_length(self):
        for s in (5, 13, 17, 29):
            for j in (1, 5, 9, 13):
                b = (j+1)//2
                left = sum(s**i for i in range(b))
                right = s**b+1
                self.assertEqual(sum(s**i for i in range(j+1)), left*right)
                self.assertEqual(gcd(left, right), 1)
                self.assertEqual(left == 1, j == 1)
                self.assertGreater(right//2, 1)
        # At even exponent 2 the sum at 5 is a single odd prime.
        self.assertEqual(sum(divisors(25)), 31)

    def test_double_period(self):
        # Growth compares the whole range, including the tight initial step.
        self.assertEqual((2**3*3**2, 3*5**2), (72, 75))
        for k in range(2, 51):
            self.assertLess(2**(k+1)*(k+1)**2, 3*5**k)
        self.assertGreater(2**3*3**2, 3*3**2)
        # The period comparison is realized at s=73, p=37 and k=8.
        self.assertTrue(prime(73) and prime(37))
        self.assertEqual(73+1, 2*37)
        self.assertEqual(sum(37**i for i in range(9)) % 73, 0)
        self.assertEqual(2**9, 7*73+1)
        # A factor in the wrong class allows the entire gap.
        self.assertTrue(prime(7))
        self.assertEqual(2**3-1, 7)
        self.assertGreater(3*7, 2**3)

    def test_three_powers(self):
        n = 882**2+1
        self.assertEqual(powers(n), {5: 2, 29: 2, 37: 1})
        self.assertLess(29**4, n)
        self.assertGreater(3*29**4, 2*n)
        self.assertNotEqual(sum(divisors(n)), 2*n)
        # A multiplier of two occurs for a full power in the even case.
        self.assertEqual(sum(divisors(28)), 2*28)
        self.assertEqual((sum(divisors(4)), sum(divisors(7))), (7, 2*4))


    def test_donor_three(self):
        for q, p in ((7, 19), (13, 61)):
            self.assertEqual(sum(divisors(q*q)), 3*p)
            self.assertEqual(sum(p**j for j in range(6)) % q, 0)
            self.assertEqual(3**6 % q, 1)
            self.assertLessEqual(q*q, 3**6)
            # Divisibility by three recurs, but the other factors do not fit.
            late = sum(q**j for j in range(9))
            self.assertEqual(late % 3, 0)
            self.assertGreater(len(powers(late)), 2)
            self.assertNotEqual((3*p**8) % late, 0)
        # A square can pass the doubled equation alone.
        self.assertEqual(2*9, 3*sum(divisors(5)))
        self.assertNotEqual(sum(divisors(9)), 3*5)

    def test_third_repeat_and_growth(self):
        for p in (7, 13, 19, 31, 61):
            for length in range(1, 10):
                b = sum(p**j for j in range(length))
                self.assertEqual(sum(p**j for j in range(3*length)) % (3*b), 0)
        # Without p = 1 modulo 3, a tripled length need not suffice.
        self.assertNotEqual(sum(5**j for j in range(3)) % 3, 0)
        self.assertGreater(2*(3*5)**2, 4**4)
        for k in range(5, 90):
            self.assertLess(2*(3*(k+1))**2, 4**k)
            self.assertLess(2*3**(k+1)*(3*(k+1))**2, 3*13**k)

    def test_five_powers(self):
        n = 142**2+1
        self.assertEqual(powers(n), {5: 1, 37: 1, 109: 1})
        self.assertLess(3*109**2, 2*n)
        self.assertGreater(5*109**2, 2*n)
        self.assertNotEqual(sum(divisors(n)), 2*n)
        # The oddness restriction cannot be dropped.
        self.assertEqual(sum(divisors(28)), 56)
        self.assertGreater(5*7**2, 56)

    def test_lift_factor_and_large_prime(self):
        for h in range(1, 110):
            p, b = (2*h)**2+1, h*h+1
            z = (p+2)*h
            self.assertEqual(z*z+1, p*p*b)
            self.assertEqual(gcd(p*p, b), 1)
            self.assertLess(2*b, p)
            factors = powers(z*z+1)
            for r, k in powers(p).items():
                self.assertEqual(factors[r], 2*k)
            self.assertEqual({r for r in factors if 2*r > p}, {p} if prime(p) else set())
        # The first period and exact square alone also hold for composite 65.
        self.assertLess(67*4, 65**2)
        self.assertEqual(powers((67*4)**2+1), {5: 2, 13: 2, 17: 1})

    def test_whole_period(self):
        for p in range(3, 200, 2):
            for h in range(p+1):
                z = (p+2)*h
                self.assertEqual((z*z+1) % (p*p) == 0, (2*h)**2+1 == p)
        # Later periods admit a match even though 13 is not an even input norm.
        self.assertEqual(915, (13+2)*61)
        self.assertEqual((915**2+1) % 13**2, 0)
        self.assertGreater(2*61, 2*13)
        self.assertNotEqual(122**2+1, 13)
        # At the excluded unit, zero passes the divisibility test.
        self.assertEqual((0**2+1) % 1, 0)

    def test_lift_step(self):
        for h in range(1, 26):
            b = (2*h)**2+1
            for p in divisors(b):
                v = b//p
                hits = [y for y in range(2*p) if (((p*y+2)*h)**2+1) % (p*p) == 0]
                self.assertEqual(hits, [v % p, v % p + p])
                if prime(p) and p > 2*h:
                    self.assertEqual(hits[0], v)
                    self.assertEqual(hits[0] == 1, prime(b))
        # For smaller p the unit can be a false positive.
        self.assertEqual((122**2+1)//13 % 13, 1)
        self.assertFalse(prime(122**2+1))

    def test_lift_index(self):
        for h, p, v in ((1, 5, 1), (4, 13, 5), (5, 101, 1)):
            self.assertEqual((2*h)**2+1, p*v)
            self.assertEqual([y for y in range(p) if (((p*y+2)*h)**2+1) % (p*p) == 0], [v])
            self.assertEqual(powers(((p*v+2)*h)**2+1)[p], 2)
        # At 8 the unit misses, while the fifth index hits.
        self.assertNotEqual(((13+2)*4)**2 % 169, 168)
        self.assertEqual(((13*5+2)*4)**2 % 169, 168)


    def test_residue_product_return(self):
        for p in range(2, 80):
            if not prime(p):
                continue
            band = list(range(1, p))
            for a in range(1, 2*p+1):
                moved = sorted(a*i % p for i in band)
                self.assertEqual(moved == band, a % p != 0)
                self.assertEqual(pow(a, p-1, p) == 1, a % p != 0)
        # A nonzero multiplier can merge two distinct rows at a composite.
        self.assertEqual(3*1 % 9, 3*4 % 9)
        self.assertNotEqual(pow(3, 8, 9), 1)

    def test_prime_length_class(self):
        for q in (2, 3, 5, 7, 11, 13, 17):
            for g in (2, 3, 5, 7):
                s = sum(q**i for i in range(g))
                for p in powers(s):
                    self.assertTrue(p == g or p % g == 1)
        # The length prime can itself occur, and a composite length can fail.
        self.assertEqual(sum(11**i for i in range(5)), 5*3221)
        self.assertTrue(prime(3221))
        self.assertEqual((3221 % 5, 3221 % 4), (1, 1))
        self.assertEqual(sum(2**i for i in range(4)), 3*5)
        self.assertNotEqual(3 % 4, 1)

    def test_length_at_five(self):
        self.assertEqual(sum(divisors(25)) % 4, 3)
        for p in (11, 31, 41, 61, 101):
            s = 0
            for length in range(1, 501):
                s = (s*p+1) % 625
                for u in (5, 25, 125, 625):
                    self.assertEqual(s % u == 0, length % u == 0)
        # Excluding p outside the unit class matters even at length two.
        self.assertEqual((19+1) % 5, 0)
        self.assertNotEqual(2 % 5, 0)

    def test_five_repeated_lengths(self):
        for p, g in ((7, 3), (11, 5), (29, 7), (41, 5)):
            for length in range(1, 18):
                b = (p**length-1)//(p-1)
                repeat = (p**(g*length)-1)//(p-1)
                self.assertEqual(repeat % (g*b), 0)
        self.assertNotEqual(sum(3**i for i in range(5)) % 5, 0)

    def test_five_growth(self):
        self.assertFalse(2*25**2 <= 21**2)
        self.assertTrue(2*25**2 <= 41**2)
        for j in range(25, 150):
            length = 2*j
            self.assertLess(10*(10*j)**2, 2**(j-1))
            self.assertLess(2*25**length*(5*length)**2, 5*41**(length-1))
        self.assertGreater(10*(10*19)**2, 2**18)

    def test_triple_limit(self):
        n = 268**2+1
        factors = powers(n)
        self.assertEqual(factors, {5: 2, 13: 2, 17: 1})
        self.assertTrue(all(5*p**(2*i) < 2*n for p, i in factors.items()))
        self.assertGreater(3*169**2, n)
        self.assertNotEqual(sum(divisors(n)), 2*n)
        self.assertEqual(sum(divisors(28)), 2*28)
        self.assertGreater(3*7**2, 28)

    def test_cube_limit(self):
        for x in range(1, 501):
            b = x*x+1
            factors = powers(b)
            for d in divisors(x):
                hit = any((p-1) % d == 0 for p in factors)
                if d**3 > x*x:
                    self.assertEqual(hit, prime(b))
                if not prime(b) and hit:
                    self.assertLessEqual(d**3, x*x)
                if d > 1 and d**3 == x*x:
                    self.assertEqual((x//d)**2, d)
                    self.assertEqual(b, (d+1)*(d*d-d+1))
                    self.assertFalse(prime(b))
        # Dropping d|x or the class condition yields false positives.
        self.assertEqual(8**2+1, 5*13)
        self.assertEqual(12 % 6, 0)
        self.assertGreater(6**3, 8**2)
        self.assertNotEqual(8 % 6, 0)
        self.assertTrue(all(p % 8 != 1 for p in (5, 13)))
        self.assertGreater(8**3, 8**2)

    def test_cube_boundary(self):
        for t in range(2, 18):
            d, x = t*t, t**3
            self.assertEqual(x*x, d**3)
            self.assertEqual(x*x+1, (d+1)*(d*d-d+1))
            self.assertEqual((d*d-d+1) % d, 1)
        for x, d in ((8, 4), (64, 16)):
            self.assertTrue(prime(d+1))
            self.assertEqual(powers(x*x+1), {d+1: 1, d*d-d+1: 1})
        self.assertTrue(prime(1**2+1))

    def test_power_class(self):
        for a in range(2, 18):
            for r in (1, 2, 4):
                for p in powers(a**(2*r)+1):
                    self.assertTrue(p == 2 or p % (4*r) == 1)
        # r = 3 leaves the factor 5 at the diamond.
        self.assertEqual((2**6+1) % 5, 0)
        self.assertNotEqual(5 % 12, 1)

    def test_cube_obstruction(self):
        for r in (2, 4):
            d, x = 4*r, r**(3*r)
            factors = powers(x*x+1)
            self.assertEqual(x % d, 0)
            self.assertLess(d**3, x*x)
            self.assertGreater(len(factors), 1)
            for p in factors:
                self.assertGreater(p, d)
                self.assertEqual(p % d, 1)
        self.assertEqual(powers(64**2+1), {17: 1, 241: 1})
        self.assertLess(8**3, 64**2)
        self.assertEqual(16**3, 64**2)


if __name__ == "__main__":
    unittest.main()
