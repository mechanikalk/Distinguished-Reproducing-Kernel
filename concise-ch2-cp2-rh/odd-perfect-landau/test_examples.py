"""Small independent examples. These computations supply no premise to Lean."""
from math import factorial, gcd, isqrt, lcm, prod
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


class CapAndNormExamples(unittest.TestCase):
    def test_adjacent_returns_keep_the_sign(self):
        # Actual local readings of both signs. No perfect n is assumed.
        for p, k, q, g, x in ((3, 51, 53, 2, 3), (13, 20, 337, 2, 2)):
            self.assertTrue(prime(p) and prime(q))
            self.assertEqual(sum(divisors(q)), g*p**x)
            self.assertEqual(gcd(g, p*q), 1)
            self.assertEqual(sum(p**i for i in range(k+1)) % q, 0)
            u, c = divmod(k+1, x)
            G = g*(q-1)
            self.assertEqual((p**c - (-G)**u) % q, 0)
            self.assertEqual((G**(u+1)*p**(x-c) - (-1)**(u+1)) % q, 0)
            self.assertNotEqual((p**c + (-G)**u) % q, 0)
            self.assertNotEqual(p**c % (g**u), 0)
            self.assertLessEqual(q, 2*(2*g)**u)

    def test_powers_fold_below_the_last_place(self):
        # Simultaneous signed expansion, discarding only multiples of q^j.
        for q in (3, 5, 13, 53):
            for j in range(1, 6):
                Y = q**j
                pairs = [(q**i, 0) for i in range(j)]
                for u in range(8):
                    a, b = pairs[0]
                    self.assertLessEqual(max(a, b), (2**u)*q**(j-1))
                    self.assertEqual(((q-1)**u+b-a) % Y, 0)
                    pairs = [(c+b, d+a) for (a,b), (c,d) in zip(pairs, pairs[1:]+[(0,0)])]

    def test_large_repeated_prime_factors_do_not_select_one(self):
        # b=1, T=2, W=4, R=WT, C=1. Both members and repeats
        # qualify on this finite interval. Neither norm is prime.
        cluster = ((164, 2069, 13), (166, 1621, 17))
        repeats = ((190, 2777, 13), (140, 1153, 17))
        for (a, p, q), (b, r, t) in zip(cluster, repeats):
            self.assertTrue(162 < a <= 166 and p != r and q == t)
        self.assertEqual(gcd(cluster[0][2], cluster[1][2]), 1)
        for x, p, q in cluster + repeats:
            self.assertTrue(1 < x <= 2**8 and x % 2 == 0)
            self.assertEqual(powers(x*x+1), {q: 1, p: 1})
            self.assertTrue(8*x < p and 8*q <= x)
            self.assertLessEqual(x**q, 2**x)
            self.assertLess(x**x, 2**p)
            self.assertEqual((gcd(21**2+1, q), gcd(21, q)), (q, 1))
            self.assertGreater(q, 1)

    def test_one_norm_and_its_input_read_complementary_parts(self):
        y = 273
        self.assertLess(y, 293*373)
        for x, p, q, c, t in ((138, 293, 65, 5, 13), (104, 373, 29, 29, 1)):
            n = x*x + 1
            self.assertTrue(prime(p) and p > x and p*q == n)
            self.assertEqual(c, min(powers(q)))
            self.assertEqual(c*t, q)
            for value, part in ((y*y+1, c), (y, t)):
                self.assertEqual(gcd(value, q), part)
                self.assertEqual([j for j in range(1, x+1) if n % j == value % j == 0],
                                 divisors(part))
        # A square cofactor in 82^2+1 = 269 * 25 cannot be split this way.
        self.assertEqual(82**2+1, 269*25)
        self.assertFalse(any(gcd(z*z+1, 25) == gcd(z, 25) == 5 for z in range(25)))
        # Colliding primes in two squarefree cofactors can also prevent a return.
        # For 13*17 we must put 13 on the norm. For 5*13 it must divide the input.
        self.assertFalse(any(gcd(z*z+1, 221) == 13 and gcd(z, 65) == 13
                             for z in range(lcm(221, 65))))


class DistinctPrimeAndCofactorExamples(unittest.TestCase):
    def test_slope_depends_on_all_distinct_rows(self):
        for n in range(2, 1200):
            rows = set(powers(n))
            t = min(rows) - 1
            self.assertLess(t*sum(divisors(n)), (t+len(rows))*n)
        # At six the least prime reaches the exact count. Omitting
        # the row for three gives a false strict inequality.
        self.assertEqual(sum(divisors(6)), 2*6)
        self.assertEqual(min(powers(6)), len(powers(6)))

    def test_gap_uses_the_same_excess(self):
        seen = set()
        for p in (3, 5, 7):
            for k in range(1, 6):
                A = p**k
                for m in (1, 11, 13*17):
                    s = sum(p**i for i in range(k+1))*sum(divisors(m))
                    for u in (4, 8, 12):
                        for v in range(1, u+1):
                            g = v*s-u*A*m
                            if g < 0 or v*s % 4 == 0:
                                continue
                            G = p*v*sum(divisors(m)) - u*(p-1)*m
                            self.assertEqual(A*G, (p-1)*g+v*sum(divisors(m)))
                            self.assertGreater(G, 0)
                            self.assertNotEqual((p*v*sum(divisors(m))) % 4, 0)
                            seen.add(p)
        self.assertEqual(seen, {3, 5, 7})

    def test_local_split_before_cubic_condition(self):
        # Local divisibilities alone do not assert perfection.
        branches = set()
        for K, r, k, A, p, j, v in ((9, 13, 2, 169, 61, 3, 507),
                                    (27, 3, 4, 81, 11, 11, 297),
                                    (40, 3, 10, 59049, 3851, 23, 150903)):
            self.assertTrue(prime(p) and prime(r))
            self.assertEqual(A, r**k)
            b = sum(r**x for x in range(k+1))
            self.assertEqual(b, p*j)
            self.assertEqual((b % 2, v % 2, v % j, (p+1)*v % A), (1, 1, 0, 0))
            self.assertLessEqual(v, K*p)
            self.assertLess(b, 2*v)
            self.assertLess(j, 2*K)
            i = T = v//j
            while T % r == 0:
                T //= r
            self.assertLess(T, 2*K)
            back = (p+1) % r == 0
            branches.add(back)
            if back:
                G = (r-1)*v-i
                self.assertEqual(G % (A*T), 0)
                self.assertGreater(G, A)
                self.assertLess(T, K)
                self.assertLessEqual(r, K)
            else:
                self.assertEqual(v % (A*T), 0)
        self.assertEqual(branches, {False, True})

    def test_pure_lengths_divide_predecessor(self):
        pairs = [(q, a, r) for q in range(3, 80, 2) if prime(q)
                 for a in (2, 4) for r in powers(sum(q**j for j in range(a+1)))
                 if len(powers(sum(q**j for j in range(a+1)))) == 1]
        self.assertIn((3, 2, 13), pairs)
        for q, a, r in pairs:
            self.assertTrue(prime(a+1))
            self.assertEqual((r-1) % (a+1), 0)

    def test_size_and_prime_length_are_both_needed(self):
        # Small extra factors can survive if the length is composite,
        # or if the extra factor reaches the prime length itself.
        self.assertEqual(sum(3**i for i in range(4)), 5*8)
        self.assertEqual(sum(7**i for i in range(3)), 19*3)
        for r in (3, 5, 7, 11):
            for k in range(1, 10):
                b = sum(r**i for i in range(k+1))
                for p in powers(b):
                    j = b//p
                    if (j+1)**2 <= k:
                        self.assertTrue(prime(k+1))
                        self.assertEqual(j, 1)
                    if prime(k+1) and j < k+1:
                        self.assertEqual(j, 1)

    def test_shared_squarefree_cofactor_can_survive(self):
        for b, R, q, xs in (
                (4, 4, 13, (60, 720, 840)),
                (0, 16, 5, (88, 92, 102, 108, 152, 158, 178, 188,
                            198, 202, 222, 238, 248, 258, 262, 272))):
            B, T = b+1, len(xs)
            Y = 2**(4*B)
            self.assertGreaterEqual(R, T)
            if b == 0:
                self.assertEqual(T, Y)
            self.assertTrue(prime(q))
            self.assertEqual([d for d in divisors(q) if d <= B], [1])
            marks = set()
            for x in xs:
                p, rem = divmod(x*x+1, q)
                self.assertEqual((x % 2, rem), (0, 0))
                self.assertGreater(x, b)
                self.assertLessEqual(x.bit_length(), Y*Y*T)
                self.assertLessEqual(R*q, x)
                self.assertGreater(p, R*x)
                self.assertTrue(prime(p))
                self.assertEqual(powers(x*x+1), {q: 1, p: 1})
                self.assertFalse(prime(x*x+1))
                marks.add(p)
            self.assertEqual(len(marks), T)



class PrimeLengthAndBranchExamples(unittest.TestCase):
    def test_split_and_odd_part_at_a_local_reading(self):
        # Test the split and the congruence only. Here u does not divide R.
        R, r, u = 55**2, 7, 589
        self.assertEqual(sum(divisors(R)), r*u)
        self.assertEqual(R % r, u % r)
        self.assertNotEqual(R % u, 0)
        parts = [q**j for q, j in powers(R).items()]
        Y = prod(a for a in parts if sum(divisors(a)) % r)
        self.assertEqual(Y, 25)
        self.assertEqual(u % sum(divisors(Y)), 0)
        self.assertLess(Y, u)
        self.assertEqual(pow(R//Y, 3, r), 1)
        self.assertEqual(u**3-Y**3, 7*29188692)
        self.assertNotEqual((u-Y) % r, 0)

    def test_missing_unit_residue(self):
        R, r, u, Y = 81*49*121, 19, 2541, 81
        self.assertEqual(prod(sum(divisors(a)) for a in (81, 49, 121)), r**2*u)
        self.assertEqual(R % u, 0)
        self.assertEqual(R//u % r, r-1)
        self.assertEqual(u % sum(divisors(Y)), 0)
        self.assertEqual((u**9-Y**9) % r, 17)

    def test_local_second_return_with_prime_reading(self):
        r, k, q, j, x = 13, 4, 3, 2, 1
        p = sum(r**i for i in range(k+1))
        self.assertTrue(prime(p))
        self.assertEqual((p+1)//2, 3**4*191)
        self.assertEqual(sum(divisors(q**j)), r**x)
        self.assertEqual(pow(r, x, q), 1)
        self.assertEqual((r**(k+1)+r-2) % q, 0)
        self.assertEqual(pow(r, 2*(k+1), q), (r-2)**2 % q)
        m = j+1
        self.assertLess(x, (4*m+1)*2*m)
        # The exponent of three in the half differs from j. The
        # local size theorem does not require this to be a full power.
        self.assertNotEqual(powers((p+1)//2)[q], j)

    def test_second_base_one_collapses_the_grid(self):
        r, x, K, N = 3, 46, 5, 11
        q, s = (r**23+1)//4, (r-2)**2
        self.assertTrue(prime(q))
        self.assertEqual(pow(r, x, q), s)
        self.assertEqual(s, 1)
        self.assertLess(r**(2*K+N), q)
        self.assertGreater(K*N, x)
        entries = {s**i*r**a for i in range(K) for a in range(N)}
        self.assertEqual(len(entries), N)

    def test_grid_labels_need_the_whole_width(self):
        J, m = 19, 5
        W = (4*m+1)*2*m
        labels = set(range(J)) | {J+j*W+x for j in range(m) for x in range(W)}
        self.assertEqual(labels, set(range(J+m*W)))
        self.assertEqual(J+2*W+W, J+3*W)

    def test_one_branch_for_multiple_old_norms(self):
        b, R, q, c, y = 3, 4, 13, 13, 8
        self.assertGreater(c, b*b+1)
        self.assertEqual([i for i in range(0, c, 2) if (i*i+1) % c == 0], [y])
        self.assertEqual(y*y+1, c*5)
        self.assertEqual(gcd(5, q), 1)
        self.assertFalse(prime(y*y+1))
        for x in (60, 720, 840):
            n = x*x+1
            p, rem = divmod(n, q)
            self.assertEqual(rem, 0)
            self.assertTrue(prime(p))
            self.assertLess(R*x, p)
            self.assertLessEqual(R*q, x)
            self.assertLess(R*y, x)
            self.assertEqual(gcd(n, y*y+1), c)

    def test_least_prime_and_unit_are_separate(self):
        for x, p, q, c, y, t in ((476, 601, 377, 13, 8, 5), (30, 53, 17, 17, 4, 1)):
            self.assertTrue(prime(p) and p > x)
            self.assertEqual(x*x+1, p*q)
            self.assertEqual(c, min(powers(q)))
            self.assertGreater(c, 3**2+1)
            self.assertEqual(y*y+1, c*t)
            self.assertEqual(gcd(t, q), 1)
            self.assertEqual(gcd(y*y+1, x*x+1), c)
            self.assertEqual(prime(y*y+1), t == 1)
        # At b=1, using thirteen instead of the least prime five
        # gives a nonunit common factor in the cofactor reading.
        x, q, c, y = 112, 65, 13, 8
        self.assertEqual(x*x+1, 193*q)
        self.assertEqual(y*y+1, c*5)
        self.assertEqual(gcd(y*y+1, x*x+1), 65)
        self.assertNotEqual(gcd(5, q), 1)


class ShiftAndLengthExamples(unittest.TestCase):
    def test_prime_dividing_the_stride_needs_extra_power(self):
        # Both strides preserve 5. Only the second freezes its exponent.
        self.assertEqual(powers((2+10*3)**2+1)[5], 2)
        for j in range(1, 21):
            n = (2+50*j)**2+1
            self.assertEqual(powers(n)[5], 1)
        self.assertEqual(powers(52**2+1), {5: 1, 541: 1})
        self.assertGreater(541, 10*52)

    def test_two_distance_products(self):
        for a, stride, k in ((2, 50, 12), (8, 14, 15), (9, 6, 10)):
            inputs = [a+stride*j for j in range(k+1)]
            factors = [powers(x*x+1) for x in inputs]
            for p in set().union(*factors):
                if stride % p == 0:
                    continue
                def part(v):
                    power = 1
                    while v % (power*p) == 0:
                        power *= p
                    return power

                norms = [p**f.get(p, 0) for f in factors]
                c = norms.index(max(norms))
                sums = [part(inputs[c]+x) for x in inputs]
                h = sums.index(max(sums))
                cover = max(norms)
                for j in range(k+1):
                    cost = (abs(j-c) or cover) * (abs(j-h) or cover)
                    self.assertEqual(cost % norms[j], 0)
                self.assertEqual((factorial(2*k)*cover**2) % prod(norms[1:]), 0)

    def test_unique_first_input_and_depth(self):
        chain = [2, 8, 60, 2710, 209394]
        marks = [5, 13, 277, 26513, 1653749]
        self.assertTrue(prime(chain[0]**2+1))
        for y, x, p, q in zip(chain, chain[1:], marks, marks[1:]):
            n = x*x+1
            self.assertEqual(powers(n), {p: 1, q: 1})
            self.assertLess(x, q)
            self.assertEqual(gcd(y*y+1, n), p)
            self.assertEqual(next(t for t in range(0, x, 2) if gcd(t*t+1, n) > 1), y)
            self.assertEqual(n % (y*y+1) == 0, prime(y*y+1))
        # The prime 5 at the start need not divide the final norm.
        self.assertEqual(gcd(chain[-1]**2+1, 5), 1)

    def test_first_input_requires_earliest_contact(self):
        x = 252
        n = x*x+1
        self.assertEqual(powers(n), {5: 1, 13: 1, 977: 1})
        self.assertEqual(n % (8*8+1), 0)
        self.assertFalse(prime(8*8+1))
        self.assertEqual(gcd(n, 2*2+1), 5)

    def test_unit_power_reads_one_more_place(self):
        # Only the local readings are tested, without odd perfection.
        for q, j, r, k in ((3, 2, 13, 4), (5, 2, 31, 18)):
            p = sum(r**i for i in range(k+1))
            Y = q**j
            self.assertEqual(sum(divisors(Y)), r)
            self.assertEqual((p+1) % (2*Y), 0)
            self.assertEqual((r-1) % q, 0)
            self.assertEqual((r+r**(k+1)-2) % (q*Y), 0)
            self.assertEqual(((2*q-1)*(q-1)**k+1) % (q*Y), 0)
            self.assertLess(j+1, k+1)

    def test_a_prime_hit_does_not_give_the_full_power(self):
        # The prime 3 alone divides the half reading, but the unit
        # comparison modulo 27 fails at k=10.
        r, k, q, j = 13, 10, 3, 2
        half = (sum(r**i for i in range(k+1))+1)//2
        self.assertEqual(half % q, 0)
        self.assertNotEqual(half % q**j, 0)
        self.assertNotEqual((r+r**(k+1)-2) % q**(j+1), 0)

    def test_equal_lengths_fail_the_first_prime_test(self):
        r, q, j, k = 13, 3, 2, 2
        self.assertEqual(sum(divisors(q**j)), r)
        self.assertEqual((r-1) % (j+1), 0)
        p = sum(divisors(r**k))
        self.assertEqual(p % (k+1), 0)
        self.assertFalse(prime(p))



class MixedAndExactExamples(unittest.TestCase):
    def test_divisor_in_the_product_only(self):
        # Local inputs only. No odd perfect number is assumed.
        for q, j, r, g, k, u, common in ((3, 2, 13, 1, 10, 3, 3),
                                          (11, 4, 3221, 5, 46, 605, 121),
                                          (29, 2, 67, 13, 66, 13, 841)):
            y = q**j
            z = (sum(r**i for i in range(k+1))+1)//2
            self.assertTrue(prime(q) and prime(r))
            self.assertEqual(sum(divisors(y)), g*r)
            self.assertEqual(u % g, 0)
            self.assertLessEqual(4*u, r)
            self.assertEqual((u*z) % y, 0)
            self.assertEqual(gcd(y, z), common)
            self.assertLessEqual(y, u*common)
            self.assertEqual(z % y != 0, q in (3, 11))
            sign = -(r-2)*(-g*(q-1))**(k+1)
            self.assertEqual((1-sign) % common, 0)

    def test_shorter_sum_need_not_divide(self):
        self.assertEqual(9 % 3, 0)
        self.assertLess(sum(divisors(3)), sum(divisors(9)))
        self.assertNotEqual(sum(divisors(9)) % sum(divisors(3)), 0)

    def test_adjust_before_matching(self):
        for y in range(0, 44, 2):
            for g in divisors(y*y+1):
                j = (y*y+1)//g - 1
                z = (g*j+2)*(y//2)
                self.assertEqual((z-y) % g, 0)
                self.assertEqual((z*z+1-g) % (g*g), 0)
                self.assertEqual(gcd((z*z+1)//g, g), 1)
        # Matching y modulo g alone can expose too much of the old norm.
        self.assertEqual((68-18) % 5, 0)
        self.assertEqual(gcd(68*68+1, 325), 25)

    def test_unit_contact_can_still_be_composite(self):
        x, p, q = 64, 241, 17
        self.assertEqual(x*x+1, p*q)
        self.assertGreater(p, 2*x)
        self.assertLessEqual(2*q, x)
        self.assertEqual(gcd(65, x*x+1), 1)
        self.assertTrue(avoids(x, 10))
        self.assertFalse(prime(x*x+1))
        for i in range(1, 11):
            self.assertEqual(gcd(i, x*x+1), 1)
            self.assertEqual(gcd(i, q), 1)

    def test_split_with_shared_multiplicity(self):
        for y, g, h, x, q, z, s in ((8, 5, 13, 118, 25, 164, 13),
                                     (18, 5, 65, 208, 85, 928, 65),
                                     (32, 25, 41, 82, 25, 114, 41)):
            r = y*y+1
            self.assertEqual(r, g*h)
            self.assertTrue(y < x < z)
            for t, v, d in ((x, q, g), (z, s, h)):
                n = t*t+1
                p = n//v
                self.assertTrue(prime(p) and p > 2*t and 10 < v <= t//2)
                self.assertEqual(n, p*v)
                self.assertEqual((t-y) % d, 0)
                self.assertEqual(gcd(r, n), d)
                self.assertEqual(gcd(r, v), d)
            for a in (q, x*x+1):
                for b in (s, z*z+1):
                    self.assertEqual(gcd(a, b), gcd(g, h))
                    self.assertEqual((a*b) % r, 0)
                    self.assertNotEqual(a % r, 0)
                    self.assertNotEqual(b % r, 0)

    def test_prime_tests_lose_multiplicity(self):
        self.assertEqual(set(powers(5)), set(powers(25)))
        self.assertNotEqual(gcd(25, 5), gcd(25, 25))

    def test_gap_scaling_needs_the_base_bound(self):
        # Isolate the geometric sum and product equations. These
        # synthetic products do not claim the complementary sigma.
        for r, k, u, scale in ((13, 2, 9, 1), (37, 2, 9, 4), (101, 4, 11, 9)):
            a = r**k
            p = sum(r**i for i in range(k+1))
            n = p*a*u*((p+1)//2)
            gap = u*p**3-2*n
            self.assertLessEqual(scale*u, r)
            self.assertEqual(r*(p-a)+1, p)
            self.assertEqual(gap, u*p*((p-a)*p-a))
            self.assertTrue(0 < scale*gap < p**3)
            self.assertGreater(2*r*gap, p**3)

    def test_odd_multiplier_cannot_equal_double_bound(self):
        # 2n+k = u*b with k positive and smaller than b.
        b, bound = 7, 5
        n, k, u = 34, 2, 10
        self.assertTrue(4*b < n <= bound*b)
        self.assertTrue(0 < k < b)
        self.assertEqual(2*n+k, u*b)
        self.assertEqual(u, 2*bound)
        self.assertEqual(u % 2, 0)



class RaiseAndReturnExamples(unittest.TestCase):
    def test_both_lengths_supply_eleven_locally(self):
        # Only the first of the two simultaneous readings is imposed.
        for q, length, r in ((5, 5, 71), (23, 11, 3937230404603)):
            self.assertTrue(prime(q) and prime(r))
            self.assertEqual(sum(q**i for i in range(length)), 11*r)
            self.assertEqual(q % 11 == 1, length == 11)
            self.assertNotEqual((2*(length-1)*11*(q-1)-length) % r, 0)

    def test_thirteen_can_be_the_entire_sum(self):
        self.assertEqual(sum(divisors(3**2)), 13)
        self.assertFalse(prime((13-1)//2))
        self.assertEqual(sum(divisors(3**8)), 13*757)
        self.assertTrue(prime(757))

    def test_three_short_edges_with_one_unchanged_quotient(self):
        inputs = (382, 516, 670, 844)
        marks = (449, 593, 757, 941)
        for y, x, p, q in zip(inputs, inputs[1:], marks, marks[1:]):
            self.assertTrue(prime(p) and prime(q) and y < p and x < q)
            self.assertTrue(y < x <= 3*y)
            self.assertEqual(gcd(y*y+1, x*x+1), p)
            self.assertTrue(all(gcd(u*u+1, x*x+1) == 1 for u in range(0, y, 2)))
            self.assertEqual(x*x+1, p*q)
            self.assertEqual(x+y, 2*p)
            self.assertEqual((p-y)**2+1, 10*p)
            self.assertEqual(q-x, p-y+10)
        x = 2*marks[-1]-inputs[-1]
        self.assertEqual(powers(x*x+1), {5: 1, 229: 1, 941: 1})
        self.assertLess(max(powers(x*x+1)), x)

    def test_first_earlier_and_first_later_need_not_agree(self):
        y, x = 30, 76
        self.assertEqual(powers(x*x+1), {53: 1, 109: 1})
        self.assertEqual(next(u for u in range(0, x, 2) if gcd(x*x+1, u*u+1)>1), y)
        self.assertEqual(next(u for u in range(y+2, x+1, 2) if gcd(y*y+1, u*u+1)>1), 38)
        self.assertEqual(gcd(y*y+1, 38**2+1), 17)
        self.assertEqual(gcd(y*y+1, x*x+1), 53)

    def test_short_return_uses_all_three_constructions(self):
        for y, q, p, x in ((12, 5, 29, 22), (8, 5, 13, 12), (50, 41, 61, 72)):
            self.assertEqual(y*y+1, p*q)
            self.assertTrue(prime(q) and q <= y < p)
            self.assertEqual(x, y+2*q if 2*q <= y else 2*min(2*q, p)-y)
            self.assertTrue(y < x <= 2*y and x % 2 == 0)
            self.assertGreater(gcd(y*y+1, x*x+1), 1)

    def test_first_later_contact_and_both_decisions(self):
        for y in range(2, 104, 2):
            n = y*y+1
            x = next(t for t in range(y+2, 2*n, 2) if gcd(n, t*t+1)>1)
            self.assertEqual(prime(n), x > 2*y)
            self.assertEqual(prime(n), x+y == 2*n)
        self.assertEqual(powers(18**2+1), {5: 2, 13: 1})
        # An odd starting input can share 2 with the next odd input.
        self.assertEqual(gcd(3**2+1, 5**2+1), 2)

    def test_additive_delay_does_not_imply_a_prime_norm(self):
        for x, R in ((830, 10), (3696, 50), (7400, 100)):
            n = x*x+1
            self.assertEqual(powers(n), {73: 1, n//73: 1})
            self.assertGreater(n//73, R*x)
            self.assertGreater(73, 8*8+4)
            z = next(t for t in range(x+2, x+147, 2) if gcd(n, t*t+1)>1)
            self.assertTrue(8 < z-x and R*(z-x) <= 2*x)
            self.assertLessEqual(z, 2*x)



class ShareAndSquareExamples(unittest.TestCase):
    def test_nearby_repeated_squarefree_splits(self):
        # The two marked inputs differ by two. Both cofactors recur,
        # and all four marks exceed the entire scan.
        marked = ((42, 353, 5), (44, 149, 13))
        earlier = ((22, 97, 5), (34, 89, 13))
        self.assertEqual(gcd(marked[0][2], marked[1][2]), 1)
        self.assertEqual(len({p for _, p, _ in marked + earlier}), 4)
        for x, p, q in marked + earlier:
            self.assertGreater(p, 44)
            self.assertEqual(powers(x*x+1), {p: 1, q: 1})
            self.assertFalse(prime(x*x+1))
        for (_, _, q), (_, _, r) in zip(marked, earlier):
            self.assertEqual(q, r)

    def test_missing_complementary_equation(self):
        # A pure reading and a mixed one exactly exhaust the exponent.
        # The first equation alone does not imply the common square.
        p, k, v = 31, 2, 2
        c, r = 25, 61
        a, m = p**k, c*r
        self.assertEqual(sum(divisors(c)), p)
        self.assertEqual(sum(divisors(r)), v*p)
        self.assertEqual(sum(divisors(m)), v*a)
        self.assertEqual(gcd(p, m*v), 1)
        self.assertNotEqual(2*m, v*sum(divisors(a)))
        self.assertNotEqual((v*(k+1))**2 % c, 0)

    def test_initial_row_and_square_tail(self):
        for F, k in ((2, 450), (10, 500), (6, 500)):
            marked = {}
            for i in range(1, k+1):
                n = (i*F)**2+1
                p = max(powers(n))
                if p > F*k and n//p <= k:
                    marked.setdefault(p, powers(n//p))
            self.assertTrue(any(any(r >= 2 for r in q.values()) for q in marked.values()))
            for j in range(1, k+1):
                bad = sum(any(c > j and r >= 2 for c, r in q.items()) for q in marked.values())
                self.assertLessEqual(j*bad, 4*k)
            for c in range(2, isqrt(k)+1):
                if not prime(c):
                    continue
                B = k//(c*(c-1))+1
                self.assertLessEqual(sum(q.get(c, 0) >= 2 for q in marked.values()), 2*B)
                self.assertLessEqual(2*B*c*(c-1), 4*k)


class SevenfoldCycleExamples(unittest.TestCase):
    def test_both_mixed_lengths_need_the_correction(self):
        for q, j, r in ((11, 2, 19), (29, 6, 88009573)):
            self.assertTrue(prime(q) and prime(r))
            reading = sum(q**i for i in range(j+1))
            self.assertEqual(reading, 7*r)
            self.assertEqual(pow(q, j+1, 7*r), 1)
            self.assertNotEqual(2*j*7*(q-1) % r, j+1)
            if j == 6:
                self.assertEqual(q % 7, 1)
                self.assertTrue(1 < 12*(q-1) < r)
            else:
                self.assertNotEqual((q+30) % r, 0)

    def test_short_correction_alone_admits_an_extra_three(self):
        q, r = 37, 67
        self.assertTrue(prime(q) and prime(r))
        self.assertEqual(28*(q-1) % r, 3)
        self.assertEqual(q+30, r)
        self.assertEqual((q % 3, r % 3), (1, 1))
        self.assertEqual(sum(divisors(q*q)), 3*7*r)

    def test_nonunit_comparison_at_three_and_above(self):
        # Minimal v with j dividing v and A dividing (p+1)v.
        for r, k, p in ((3, 4, 11), (3, 8, 757), (7, 2, 19)):
            a = r**k
            b = sum(divisors(a))
            j, remainder = divmod(b, p)
            self.assertTrue(prime(p) and j > 1 and remainder == 0)
            v = lcm(j, a//gcd(a, p+1))
            if r == 3:
                if (p+1) % r == 0:
                    self.assertGreaterEqual(j, 8)
                    self.assertEqual(2*v-v//j, 7*a)
                    self.assertNotEqual(v % a, 0)
                else:
                    self.assertGreaterEqual(j, 4)
                    self.assertEqual(v % a, 0)
                    self.assertGreaterEqual(v, 3*a)
            else:
                # Above three, nine copies can be exact.
                self.assertEqual(j*v, 9*a)
            h = 11 if r == 3 else 9
            self.assertLess(8*b, (h+1)*a)
            self.assertLessEqual(h*a, j*v)
            self.assertLess(7*p, v)

    def test_nine_copies_at_three_lose_the_full_power(self):
        a = 3**2
        p = sum(divisors(a))
        y = (p+1)//2
        self.assertEqual((p, y), (13, 7))
        for factor in (9, 10, 11):
            v, x = factor*a, factor*y
            self.assertEqual(y*v, a*x)
            self.assertEqual(gcd(3, x) == 1 and v % 2 == 1, factor == 11)
            self.assertEqual(7*p < v, factor == 11)
            self.assertNotEqual(sum(divisors(x)), v)

    def test_cube_bound_does_not_recover_the_first_inequality(self):
        p, v = 17, 117
        m = (p+1)*v//2
        n = p*m
        self.assertEqual(powers(n), {3: 4, 13: 1, 17: 1})
        self.assertTrue(all(7*q**3 < 2*n for q in powers(n)))
        self.assertLess(v, 7*p)
        self.assertNotEqual(sum(divisors(m)), p*v)
        self.assertNotEqual(sum(divisors(n)), 2*n)

    def test_linked_squares_without_perfection(self):
        m = 7**2 * 19**2
        n = 5*m
        self.assertEqual(gcd(m, sum(divisors(m))), 19)
        self.assertEqual(sum(divisors(7**2)), 3*19)
        self.assertNotEqual(n % 9, 0)
        self.assertLess(max(powers(n).values()), 4)
        self.assertNotEqual(sum(divisors(n)), 2*n)


class LockExamples(unittest.TestCase):
    @staticmethod
    def scan(k, z, t):
        return prod(((2+t*z)*j)**2+1 for j in range(1, k+1))

    @staticmethod
    def selector(primes):
        z, m = 0, 1
        for p in primes:
            z += m*((p-z)*pow(m, -1, p*p) % (p*p))
            m *= p*p
        return z

    def test_same_two_products_for_every_mark(self):
        seen = set()
        for k in (1, 4, 6, 14, 16, 30):
            rows = [(2*j)**2+1 for j in range(1, k+1)]
            u = prod(rows)
            factors = powers(u)
            z = self.selector(factors)
            v = self.scan(k, z, 1)
            for p in factors:
                self.assertEqual(z % (p*p), p)
            for t in range(2*k+1):
                shifted = self.scan(k, z, t)
                self.assertEqual((shifted+t*u-u-t*v) % prod(factors)**2, 0)
                for p in factors:
                    hit = shifted % (p*p) == 0
                    self.assertEqual(hit, (u+t*v-t*u) % (p*p) == 0)
                    if p > 2*k:
                        q, = [n//p for n in rows if n % p == 0]
                        seen.add(q)
                        self.assertEqual(hit, (t-q) % p == 0)
                        self.assertEqual(hit, t == q)
                        if t == 1:
                            self.assertEqual(hit, prime(p*q))
        self.assertTrue({1, 5, 13, 25} <= seen)

    def test_missing_hypotheses(self):
        # Without p dividing the shift, even the two-product test can fail.
        u, v, y = (self.scan(1, 1, t) for t in (0, 1, 4))
        self.assertEqual((u+4*v-4*u) % 25, 0)
        self.assertNotEqual(y % 25, 0)
        # Divisibility alone preserves the line but changes its hit.
        z = self.selector(powers(self.scan(4, 0, 0)))
        self.assertEqual(8**2+1, 13*5)
        self.assertNotEqual(self.scan(4, z, 1) % 169, 0)
        self.assertEqual(self.scan(4, z, 5) % 169, 0)
        self.assertEqual(self.scan(4, 5*z, 1) % 169, 0)
        self.assertEqual(self.scan(4, z, 5+13) % 169, 0)
        # Below the endpoint two distinct rows can supply a square together.
        rows = [((2+2*z)*j)**2+1 for j in range(1, 5)]
        self.assertEqual([j for j, n in enumerate(rows, 1) if n % 5 == 0], [1, 4])
        self.assertTrue(all(n % 25 for n in rows))
        self.assertEqual(prod(rows) % 25, 0)

    def test_two_nonzero_returns_in_the_same_scan(self):
        # One shift for the entire even column through 48.
        bound, c, m = 3, 12, 2
        k = c*m
        u = self.scan(k, 0, 0)
        z = self.selector(powers(u))
        v = self.scan(k, z, 1)
        for x, p, q in ((24, 577, 1), (48, 461, 5)):
            self.assertEqual(x % (2*c), 0)
            self.assertGreater(p, 4*k)
            self.assertTrue(prime(p))
            n = x*x+1
            self.assertEqual(n, p*q)
            self.assertGreater(n, 0)
            self.assertEqual([a for a in divisors(q) if a <= bound], [1])
            self.assertEqual(u % p, 0)
            self.assertNotEqual(u % (p*p), 0)
            self.assertEqual(v % p, 0)
            self.assertEqual(v % (p*p) == 0, n**3 == p**3)
            self.assertEqual([t for t in range(p) if (u+t*v-t*u) % (p*p) == 0], [q])
            self.assertEqual(self.scan(k, z, q) % (p*p), 0)


class ManyExamples(unittest.TestCase):
    def test_product_square_at_one_and_at_five(self):
        # One full even scan through 108, with two families at stride six.
        f, m = 6, 18
        k = f*m//2
        u = LockExamples.scan(k, 0, 0)
        z = LockExamples.selector(powers(u))
        v = LockExamples.scan(k, z, 1)
        shifted = [LockExamples.scan(k, z, t) for t in range(m+1)]
        for q, rows in ((1, {11: 4357, 14: 7057, 15: 8101}),
                        (5, {13: 1217, 17: 2081, 18: 2333})):
            self.assertEqual(len(set(rows.values())), 3)
            self.assertEqual([d for d in divisors(q) if d <= 3], [1])
            for j, p in rows.items():
                self.assertTrue(prime(p) and p > f*f*m)
                self.assertEqual((f*j)**2+1, p*q)
            mark = prod(rows.values())
            self.assertEqual(gcd(u, mark**2), mark)
            self.assertEqual(v % mark**2 == 0, q == 1)
            self.assertEqual([t for t, w in enumerate(shifted) if w % mark**2 == 0], [q])
            self.assertEqual([t for t in range(m+1) if (u+t*v-t*u) % mark**2 == 0], [q])

    def test_three_indices_need_the_stride_cover(self):
        from itertools import combinations
        for width in range(3, 9):
            f = lcm(*range(1, width+1))
            for start in range(20):
                rows = {j: (f*j)**2+1 for j in range(start+1, start+width+1)}
                for i, j in combinations(rows, 2):
                    self.assertEqual((i+j) % gcd(rows[i], rows[j]), 0)
                for i, j, k in combinations(rows, 3):
                    self.assertEqual(gcd(rows[i], rows[j], rows[k]), 1)
        # Three marks per block, but the hits of five span both blocks.
        rows = {j: (6*j)**2+1 for j in range(13, 19)}
        for block in ((13, 14, 15), (16, 17, 18)):
            self.assertTrue(all(max(powers(rows[j])) > 648 for j in block))
            self.assertEqual(gcd(*(rows[j] for j in block)), 1)
        self.assertEqual(gcd(rows[17], rows[18]), 5)
        # Widening to six introduces a gap of five, which misses the stride.
        self.assertNotEqual(6 % (18-13), 0)
        self.assertEqual(gcd(rows[13], rows[17], rows[18]), 5)

    def test_multiplier_six_without_perfection(self):
        # The sixfold equation and odd periods hold at a genuine square.
        p, a, c = 11, 11**2, 3**4
        m = 5*c
        self.assertEqual(gcd(m, p), 1)
        self.assertEqual(sum(divisors(m)), 6*a)
        self.assertEqual(sum(divisors(c)), a)
        for x in (3, 5, c, m):
            self.assertEqual(pow(x, 5, p), 1)
        j = next(j for j in range(1, c+1) if pow(p, j, c) == 1)
        self.assertEqual(j, 54)
        self.assertEqual(j*j % c, 0)
        self.assertNotEqual(pow(p, 3, c), 1)
        self.assertEqual((m, 3*sum(divisors(a))), (405, 399))
        self.assertNotEqual(sum(divisors(a*m)), 2*a*m)

    def test_seven_gap_before_perfection(self):
        # A full power supplies seven even with p in the unit class at four.
        q, p, length = 53, 409, 1378
        self.assertTrue(prime(q) and prime(p) and p % 4 == 1)
        r = q*q
        w = sum(divisors(r))
        self.assertEqual(w, 7*p)
        # Both product equations used by the gap lemma can hold locally.
        a = p**(length-1)
        b = (a*p-1)//(p-1)
        v = p**(length-2)
        self.assertEqual(7*b % r, 0)
        self.assertEqual(w*v, 7*a)
        self.assertEqual((p*v+7*(q-1)) % r, 0)
        self.assertLessEqual(r, 2*p*v)
        # The length forced by the full power of seven fails here.
        self.assertNotEqual(length % 49, 0)
        self.assertEqual(sum(divisors(49)), 3*19)

    def test_nine_times_the_square(self):
        n = 3**5*7*11*13
        blocks = powers(n)
        self.assertTrue(all(4*p**3 < n for p in blocks))
        self.assertTrue(all(4*(p**h)**2 < n for p, h in blocks.items()))
        self.assertGreater(9*(3**5)**2, 2*n)
        self.assertNotEqual(sum(divisors(n)), 2*n)


class SpacingExamples(unittest.TestCase):
    def check_group(self, inputs, q):
        x, y, z = inputs
        self.assertTrue(0 < x < y < z)
        marks = []
        for v in inputs:
            self.assertEqual(v % 2, 0)
            p, remainder = divmod(v*v+1, q)
            self.assertEqual(remainder, 0)
            self.assertTrue(prime(p) and p > v)
            self.assertEqual(prime(v*v+1), q == 1)
            marks.append(p)
        self.assertEqual(len(set(marks)), 3)
        gaps = []
        for a, b in ((x, y), (y, z), (x, z)):
            h = (b-a)//2
            gaps.append(h)
            self.assertGreater((b*b+1)//q, b+h)
            self.assertEqual(gcd(h*(h*h+1), b*b+1), q)
        self.assertEqual(gcd(prod(gaps), z*z+1), q)
        return gaps

    def test_identical_gaps_realize_four_different_cofactors(self):
        for q, x in ((1, 2), (5, 458), (13, 190), (65, 138)):
            self.assertEqual(self.check_group((x, x+114, x+234), q), [57, 60, 117])
        self.assertEqual([gcd(65, i) for i in (57, 60, 117)], [1, 5, 13])
        self.assertEqual(gcd(*(i*(i*i+1) for i in (57, 60, 117))), 390)

    def test_reading_retains_the_whole_power(self):
        for q, points in ((25, (32, 82, 118)), (125, (318, 432, 932)),
                          (169, (944, 1760, 2296)), (325, (382, 632, 668)),
                          (1105, (1152, 1942, 2452))):
            self.check_group(points, q)

    def test_only_two_and_three_remain_in_the_gaps(self):
        gaps = self.check_group((36, 66, 264), 1)
        self.assertEqual(gcd(*(i*(i*i+1) for i in gaps)), 6)
        self.assertTrue(all(gcd(x*x+1, 6) == 1 for x in (36, 66, 264)))

    def test_two_first_marks_need_the_same_cofactor(self):
        x, z = 2, 44
        h = (z-x)//2
        self.assertEqual(x*x+1, 5)
        self.assertEqual(z*z+1, 13*149)
        self.assertTrue(prime(149) and 149 > z)
        self.assertEqual(gcd(z*z+1, h*(h*h+1)), 13)
        self.assertEqual(gcd(x*x+1, z*z+1), 1)


class FiveSupplyExamples(unittest.TestCase):
    def test_prime_in_the_odd_reading(self):
        for root in range(1, 502, 2):
            total = sum(divisors(root*root)) if root < 60 else prod(
                sum(p**j for j in range(2*k+1)) for p, k in powers(root).items())
            if total % 5 == 0:
                self.assertTrue(any(p % 5 == 1 for p in powers(total)))
        self.assertEqual(sum(divisors(25)), 31)
        self.assertEqual(sum(divisors(16)), 31)
        self.assertEqual(sum(divisors(625)), 11*71)
        self.assertTrue(prime(31) and prime(11))
        # A reading divisible by five can miss that class when even.
        self.assertEqual(sum(divisors(19)), 20)
        self.assertFalse(any(p % 5 == 1 for p in powers(20)))

    def test_shorter_readings_persist(self):
        for h in range(1, 61):
            reading = sum(5**i for i in range(h+1))
            self.assertEqual(reading % 31 == 0, (h+1) % 3 == 0)
            self.assertEqual(reading % 11 == 0, (h+1) % 5 == 0)
        for q in (11, 31):
            self.assertEqual(q % 4, 3)
            self.assertEqual(q % 5, 1)
        self.assertEqual([h for h in range(1, 21) if h % 2 == 0 and
                          (h+1) % 3 and (h+1) % 5], [6, 10, 12, 16, 18])
        self.assertEqual(5**6, 15625)

    def test_a_class_in_the_reading_need_not_be_in_the_multiplier(self):
        # 11 supplies five through a five-term reading.
        m = 11**4
        p, v = 3221, 5
        self.assertTrue(prime(p))
        self.assertEqual(sum(divisors(m)), v*p)
        self.assertEqual((p % 4, p % 5), (1, 1))
        self.assertFalse(any(q % 5 == 1 for q in powers(v)))
        self.assertNotEqual(2*m, v*(p+1))


class ThreeNormExamples(unittest.TestCase):
    @staticmethod
    def norm(x):
        return x*x+1

    def test_three_inputs_read_one_copy_per_group(self):
        for cases in (((32, 25), (34, 13)), ((820, 629), (46, 29)),
                      ((34, 13), (76, 53)), ((112, 65), (30, 17)),
                      ((32, 25), (34, 13), (30, 17))):
            factors = [min(powers(q)) for _, q in cases]
            m = prod(factors)
            c = min(factors)
            h = m//c
            roots = [x for x in range(m) if self.norm(x) % m == 0]
            self.assertEqual(len(roots), 2**len(cases))
            for x in roots:
                other = [y for y in roots if y != x and (x-y) % h == 0]
                self.assertEqual(len(other), 1)
                y = other[0]
                if y > x:
                    continue
                z = m-x
                self.assertEqual(len({x, y, z}), 3)
                j = gcd(self.norm(x), self.norm(y), self.norm(z))
                self.assertEqual(gcd(m, j//m), 1)
                self.assertTrue(all(r < c for r in powers(j//m)))
                for (u, q), r in zip(cases, factors):
                    p, rem = divmod(self.norm(u), q)
                    self.assertTrue(prime(p) and p > u and rem == 0)
                    self.assertEqual(gcd(j, q), r)
                    self.assertEqual([t for t in range(1, u+1) if self.norm(u) % t == 0
                                      and j % t == 0], [1, r])
                # Adding a unit cofactor breaks the required nonunit test.
                self.assertEqual([t for t in (1, 2) if self.norm(2) % t == 0 and j % t == 0], [1])

    def test_two_can_leave_a_repeated_prime_or_an_extra_prime(self):
        for x, y, z, q, pair, wanted in (
                (57, 18, 8, 25, (57, 18), 25),
                (302, 157, 191, 629, (302, 191), 629)):
            self.assertEqual(gcd(q, *map(self.norm, pair)), wanted)
            self.assertEqual(gcd(q, *map(self.norm, (x, y, z))), min(powers(q)))

    def test_the_triple_can_contain_smaller_primes(self):
        m = 13*53
        x, y, z = 242, 83, 447
        self.assertEqual(x+z, m)
        self.assertEqual((x-y) % 53, 0)
        j = gcd(*map(self.norm, (x, y, z)))
        self.assertEqual(j, 5*m)
        self.assertEqual([gcd(j, q) for q in (13, 53)], [13, 53])
        self.assertEqual(gcd(j, 65), 65)
        self.assertEqual(max(powers(65)), 13)


class FivefoldReadingExamples(unittest.TestCase):
    def test_both_signs_and_the_lower_endpoint(self):
        for x in range(5, 100, 2):
            a = x*x
            plus = x**4+x**3+x*x+x+1
            minus = x**4-x**3+x*x-x+1
            h = a+(x-1)//2
            r = 2*a-x
            self.assertTrue(h*h < plus < (h+1)**2)
            self.assertTrue(r*r < 4*minus < (r+1)**2)
            self.assertEqual(gcd(plus, minus), 1)
            self.assertEqual(plus*minus, 1+(a+a*a)*(a*a+1))
            self.assertEqual((a-1)*plus*minus+1, a**5)
            for q in powers(plus).keys() | powers(minus).keys():
                if q != 5:
                    self.assertEqual(q % 5, 1)
                    self.assertNotEqual(a % q, 1)
        self.assertEqual(sum(3**i for i in range(5)), 11**2)

    def test_five_can_be_on_either_side(self):
        for p in (29, 41):
            block = sum(p**(2*i) for i in range(5))
            self.assertEqual(sum(p**i for i in range(10)), (p+1)*block)
            plus = sum(p**i for i in range(5))
            minus = sum((-p)**i for i in range(5))
            self.assertEqual((plus % 5 == 0, minus % 5 == 0), (p == 41, p == 29))
            self.assertEqual(block, plus*minus)
            self.assertEqual(gcd(p+1, block), 5 if p == 29 else 1)
            m = 25*(p+1)*block//2
            self.assertEqual(m % 2, 1)
            self.assertEqual(2*m, 25*sum(p**i for i in range(10)))
            self.assertNotEqual(isqrt(m)**2, m)

    def test_new_divisor_reading_bound_is_stronger_than_the_square(self):
        q, n = 25, 9725
        self.assertEqual(powers(n), {5: 2, 389: 1})
        self.assertLessEqual(25*q*sum(divisors(q)), 2*n)
        self.assertLess(26*q*q, 2*n)
        self.assertGreater(26*q*sum(divisors(q)), 2*n)
        self.assertNotEqual(sum(divisors(n)), 2*n)


class RootProductExamples(unittest.TestCase):
    @staticmethod
    def roots(m):
        return [x for x in range(m) if (x*x+1) % m == 0]

    def test_exact_root_product_and_projection(self):
        m = 1
        self.assertEqual(self.roots(m), [0])
        for h, p in enumerate((5, 13, 17, 29), 1):
            small = self.roots(m)
            choices = self.roots(p)
            actual = self.roots(m*p)
            self.assertEqual(len(actual), 2**h)
            self.assertEqual({(x % m, x % p) for x in actual},
                             {(x, y) for x in small for y in choices})
            m *= p
            even = [x for x in actual if x % 2 == 0]
            self.assertEqual(len(even), 2**(h-1))
            self.assertEqual(sorted(m-x for x in even), [x for x in actual if x % 2])
        self.assertEqual(len(self.roots(5*5)), 2)
        self.assertEqual(len(self.roots(5*7)), 0)
        self.assertEqual(len(self.roots(2*5)), 2)

    def test_only_the_least_even_root_can_supply_a_new_prime(self):
        for m in (65, 85, 145, 221, 1105, 1885):
            even = [x for x in self.roots(m) if x % 2 == 0]
            for x in even:
                for q in powers(x*x+1):
                    if q > x:
                        self.assertEqual(x, even[0])
                        self.assertEqual(m % q, 0)
                    if x != even[0]:
                        self.assertTrue(any((y*y+1) % q == 0 for y in range(0, x, 2)))
        self.assertEqual(self.roots(65), [8, 18, 47, 57])
        self.assertGreater(max(powers(8*8+1)), 8)
        self.assertLess(max(powers(18*18+1)), 18)
        self.assertEqual([x for x in self.roots(85) if x % 2 == 0], [38, 72])
        self.assertLess(max(powers(38*38+1)), 38)

    def test_history_can_meet_every_group(self):
        # The two groups from ContactExamples have minimum 5*17.
        cofactors = (65, 17)
        m = prod(min(powers(q)) for q in cofactors)
        self.assertEqual(m, 85)
        x = 72
        n = x*x+1
        self.assertEqual(powers(n), {5: 1, 17: 1, 61: 1})
        self.assertGreater(n, max(cofactors)**2)
        self.assertLess(x, m)
        self.assertTrue(all(gcd(q, n) > 1 for q in cofactors))
        self.assertTrue(all(any((y*y+1) % p == 0 for y in range(0, x, 2)) for p in powers(n)))
        self.assertFalse(all(gcd(q, n) > 1 for q in (*cofactors, 1)))


class MultiplierClassExamples(unittest.TestCase):
    def test_one_equation_still_allows_both_multipliers(self):
        for v, m, a in ((21, 37**2, 67), (22, 109, 5)):
            self.assertTrue(prime(a) and (a*m) % 2 == 1 and gcd(a, m) == 1)
            self.assertEqual(sum(divisors(m)), v*a)
            self.assertNotEqual(2*m, v*sum(divisors(a)))
            self.assertNotEqual(sum(divisors(a*m)), 2*a*m)

    def test_seven_separates_the_two_length_tests(self):
        # These m satisfy the second equation only.
        for p, k in ((13, 5), (13, 17), (61, 5)):
            self.assertTrue(prime(p) and p % 3 == 1)
            b = sum(p**j for j in range(k+1))
            m = 21*(b//2)
            self.assertEqual(2*m, 21*b)
            self.assertEqual((m % 2, m % 9, gcd(m, p)), (1, 0, 1))
            h = (k+1)//6
            x = p**h
            self.assertEqual(m % 27 == 0, h % 3 == 0)
            self.assertEqual((x*x-x+1) % 7 == 0, p == 61)
            if m % 27:
                self.assertEqual(sum(divisors(9)), 13)
                self.assertEqual(21*p**k % 13 == 0, p == 13)
            if p == 13 or h % 3 == 0:
                self.assertEqual(x*x % 7, 1)
                self.assertNotEqual((x*x-x+1) % 7, 0)

    def test_half_length_and_twenty_five(self):
        self.assertEqual([d-1 for d in divisors(22) if d > 2 and d % 2 == 0], [21])
        self.assertEqual(powers(21), {3: 1, 7: 1})
        self.assertTrue(prime(23))
        self.assertEqual(24 % 4, 0)
        q, n = 25, 25*337
        self.assertEqual(powers(n), {5: 2, 337: 1})
        self.assertLessEqual(21*q*sum(divisors(q)), 2*n)
        self.assertLess(25*q*q, 2*n)
        self.assertGreater(25*q*sum(divisors(q)), 2*n)
        self.assertNotEqual(sum(divisors(n)), 2*n)


class ContactExamples(unittest.TestCase):
    def group(self, inputs, q):
        x, y, z = inputs
        self.assertTrue(0 < x < y < z)
        marks = []
        for a in inputs:
            p, r = divmod(a*a+1, q)
            self.assertEqual((a % 2, r), (0, 0))
            self.assertTrue(prime(p) and p > a)
            self.assertEqual(prime(a*a+1), q == 1)
            marks.append(p)
        self.assertEqual(len(set(marks)), 3)
        tests = []
        gaps = []
        for a, b in ((x, y), (y, z), (x, z)):
            h = (b-a)//2
            gaps.append(h)
            tests.append((h*(h*h+1), b*b+1))
        tests.append((prod(gaps), z*z+1))
        self.assertTrue(all(gcd(r, s) == q for r, s in tests))
        return gcd(*(v for pair in tests for v in pair))

    @staticmethod
    def contact(rows, y):
        return all(gcd(q, y) > 1 for q in rows)

    def test_first_positive_contact_and_every_earlier_miss(self):
        rows = (self.group((112, 122, 138), 65), self.group((30, 64, 106), 17))
        self.assertEqual(gcd(*rows), 1)
        self.assertEqual(powers(rows[0]), {5: 1, 13: 1})
        labels = [min(powers(q)) for q in rows]
        self.assertEqual(labels, [5, 17])
        bound = max(rows)**len(rows)
        first = next(y for y in range(1, bound+1) if self.contact(rows, y))
        self.assertEqual(first, prod(labels))
        self.assertTrue(5**len(rows) < first <= bound)
        for y in range(1, first):
            self.assertTrue(any(gcd(q, y) == 1 for q in rows))
        # Another contact need not contain the first one as a divisor.
        self.assertTrue(self.contact(rows, 13*17))
        self.assertNotEqual((13*17) % first, 0)
        self.assertTrue(self.contact(rows, 0))

    def test_unit_prevents_contact_through_the_whole_bound(self):
        rows = (self.group((2, 4, 6), 1), self.group((8, 12, 22), 5))
        self.assertFalse(any(self.contact(rows, y) for y in range(max(rows)**len(rows)+1)))

    def test_distinct_marks_can_repeat_a_least_prime(self):
        rows = (self.group((8, 12, 22), 5), self.group((32, 82, 118), 25))
        labels = [min(powers(q)) for q in rows]
        self.assertEqual(labels, [5, 5])
        self.assertEqual(gcd(*rows), 5)
        self.assertEqual(prod(labels), 5**len(rows))
        first = next(y for y in range(1, prod(labels)+1) if self.contact(rows, y))
        self.assertEqual(first, 5)
        self.assertLess(first, 5**len(rows))


class EighteenExamples(unittest.TestCase):
    def test_special_half_lengths(self):
        choices = {(s, j) for s in range(5, 19, 4) if prime(s)
                   for j in (1, 3, 5) if 18 % (s**((j+1)//2)+1) == 0}
        self.assertEqual(choices, {(5, 1), (17, 1)})
        for s in (5, 17):
            self.assertEqual((13**2+1) % s, 0)
            for length in range(1, 64, 2):
                self.assertNotEqual(pow(13, length, s), 1)

    def test_two_complementary_tests(self):
        m, a = 17*9, 13
        self.assertEqual(sum(divisors(m)), 18*a)
        self.assertNotEqual(m, 9*sum(divisors(a)))
        m, a = 9*183, 13**2
        self.assertEqual(m, 9*sum(divisors(a)))
        self.assertNotEqual(sum(divisors(m)), 18*a)

    def test_length_multiple_and_cubic_return(self):
        self.assertEqual(sum(divisors(3**2)), 13)
        self.assertEqual(sum(divisors(3**4)), 11**2)
        self.assertNotEqual(11 % 3, 1)
        for p in (7, 13, 19, 31):
            for length in range(1, 245, 2):
                b = (p**length-1)//(p-1)
                self.assertEqual(b % 81 == 0, length % 81 == 0)
                self.assertEqual((p**(3*length)-1) % (9*b), 0)

    def test_endpoint_and_whole_divisor_reading(self):
        self.assertTrue(prime(19))
        self.assertEqual([v for v in range(19, 22) if v % 4 and not prime(v)], [21])
        q, n = 25, 25*279
        self.assertEqual(n % q, 0)
        self.assertLess(21*q*q, 2*n)
        self.assertEqual(9*q*sum(divisors(q)), n)
        self.assertGreater(21*q*sum(divisors(q)), 2*n)
        self.assertNotEqual(sum(divisors(n)), 2*n)


class SingleThreeExamples(unittest.TestCase):
    def test_sixth_factor_is_not_a_square(self):
        for x in range(2, 302):
            c = x*x-x+1
            self.assertEqual(c*(x+1), x**3+1)
            self.assertTrue((x-1)**2 < c < x*x)
            self.assertEqual(gcd(c, x+1), gcd(3, x+1))
            for r in powers(c):
                self.assertTrue(r == 3 or r % 3 == 1)
            if x % 3 == 1:
                self.assertEqual(gcd(c, 3*(x+1)), 1)
        # Dropping x > 1 permits a square. Dropping the class permits three.
        self.assertEqual(1**2-1+1, 1)
        self.assertEqual(gcd(5**2-5+1, 5+1), 3)

    def test_half_reading_forces_a_shared_prime(self):
        # These satisfy the half-length comparison independently of perfection.
        for p in (13, 37, 61, 73):
            b = sum(p**i for i in range(6))
            u = b//2
            m = u*u
            self.assertEqual(2*m, u*b)
            self.assertEqual((u % 2, powers(u)[3]), (1, 1))
            c = p*p-p+1
            v = 1+p+p*p
            self.assertEqual(b, v*(p+1)*c)
            self.assertEqual(gcd(c, v*(p+1)), 1)
            shared = gcd(m//c, c)
            self.assertGreater(shared, 1)
            for r in powers(shared):
                self.assertEqual((u % r, r % 3), (0, 1))
        self.assertEqual(powers(1333), {31: 1, 43: 1})

    def test_excluding_the_prime_class_matters(self):
        for f in (5, 11, 17, 25, 55, 125):
            self.assertFalse(any(q % 3 == 1 for q in powers(f)))
        # The cofactor can supply the class even when it is composite.
        self.assertEqual(35 % 3, 2)
        self.assertEqual([q for q in powers(35) if q % 3 == 1], [7])
        self.assertEqual(sum(divisors(7**2)), 3*19)
        self.assertEqual(19 % 3, 1)

    def test_new_lower_endpoint_and_full_reading(self):
        self.assertEqual(4**2+1, 17)
        self.assertTrue(prime(17))
        self.assertEqual([v for v in range(15, 19) if v != 15 and v % 4 and not prime(v)], [18])
        a = 25
        n = 25*261
        self.assertTrue(15*a*sum(divisors(a)) <= 2*n)
        self.assertTrue(9*a*a < n < 9*a*sum(divisors(a)))
        self.assertNotEqual(sum(divisors(n)), 2*n)


class FourteenMultiplierExamples(unittest.TestCase):
    def test_the_two_readings_can_fail_separately(self):
        # The exceptional block 13 and the reading 14A can both occur.
        a, m = 31, 13*5**2
        self.assertEqual(gcd(a, m), 1)
        self.assertEqual(sum(divisors(m)), 14*a)
        self.assertNotEqual(m, 7*sum(divisors(a)))
        self.assertNotEqual(m % 7, 0)
        # Here the other reading holds, with two copies of seven.
        a, m = 11**2, 7**2*19
        self.assertEqual(m, 7*sum(divisors(a)))
        self.assertNotEqual(sum(divisors(m)), 14*a)
        self.assertEqual(sum(divisors(7**2)), 3*19)

    def test_odd_return_length_and_prime_power_growth(self):
        self.assertEqual(3**3+1, 4*7)
        for j in range(1, 52, 2):
            self.assertNotEqual(pow(3, j, 7), 1)
        for p in (5, 11, 13, 43):
            for j in (49, 147):
                self.assertLess(4*p*(7*j)**4, p**(j-1))
        self.assertFalse(4*5*(7*3)**4 < 5**2)

    def test_each_term_strengthens_the_bound(self):
        # Hypothetical necessary tests only. None of these counts is perfect.
        for a, p, n in ((5, 5, 185), (5, 5, 215), (25, 5, 5675)):
            self.assertEqual(n % a, 0)
            self.assertNotEqual(sum(divisors(n)), 2*n)
            self.assertLess(7*a*a, n)
            self.assertEqual(15*a*a < 2*n, n != 185)
            self.assertEqual(15*a*(a+a//p) <= 2*n, n == 5675)
            self.assertGreater(15*a*sum(divisors(a)), 2*n)


class SiftExamples(unittest.TestCase):
    def test_width_and_primality_both_matter(self):
        for c, indices in ((5, (21, 24, 26)), (65, (69, 74, 126))):
            marks = []
            for a in indices:
                p, rest = divmod((2*a)**2+1, c)
                self.assertEqual(rest, 0)
                self.assertTrue(prime(p) and p > 2*indices[-1])
                marks.append(p)
            self.assertEqual(len(set(marks)), 3)
            self.assertEqual(indices[-1]-indices[0]+1 <= c, not prime(c))
        self.assertEqual((21+24) % 5, 0)
        self.assertEqual((26-21) % 5, 0)

    def test_two_per_block_with_independent_lengths(self):
        for f in (2, 6, 12):
            for k in (33, 576, 1152):
                rows = [(i, (f*i)**2+1) for i in range(1, k+1)]
                selected = set()
                places = 0
                for c, width in ((5, 4), (13, 9), (17, 16), (29, 27)):
                    blocks = (k+width-1)//width
                    places += 2*blocks
                    for b in range(blocks):
                        hits = {i for i, n in rows[b*width:(b+1)*width] if n % c == 0}
                        self.assertLessEqual(len(hits), 2)
                        selected.update(hits)
                self.assertLessEqual(len(selected), places)

    def test_allowance_can_remove_real_first_marks(self):
        k, f, c = 576, 2, 857
        self.assertTrue(prime(c) and c > k)
        self.assertEqual(k//288, 2)
        marks = {}
        for i in range(1, k+1):
            n = (f*i)**2+1
            p = max(powers(n))
            if p > f*k:
                marks[i] = n//p
        self.assertEqual(marks[532], c)
        removed = {i for i in marks if marks[i] % c == 0}
        self.assertTrue(0 < len(removed) <= k//288)
        self.assertTrue(any(q != 1 and q % c for q in marks.values()))
        self.assertIn(1, marks.values())

    def test_two_stages_on_one_scan(self):
        # Finite check of the local conditions, independent of the existence threshold.
        f, m, t, length = 12, 3, 2, 1152
        width = f*m
        k = m*t*length
        u = f*k
        v = width*t*u
        self.assertEqual((width, k, u, v), (36, 6912, 82944, 5971968))
        self.assertTrue(all(f % j == 0 for j in range(1, m+1)))
        # A forbidden prime removes a real mark. Its blocks use the whole allowance.
        self.assertTrue(prime(577))
        self.assertEqual(k, 576*12)
        self.assertEqual(2*12, k//288)
        self.assertEqual((f*5768)**2+1, 577*8303041)
        self.assertTrue(prime(8303041) and 8303041 > v)
        block = tuple(range(973, 976))
        self.assertEqual((block[0]-1) % m, 0)
        self.assertEqual((f*block[0])**2+1, 41*3325097)
        self.assertLess(3325097, v)
        self.assertTrue(all(not prime((f*i)**2+1) for i in block))
        groups = {5: ((974, 27321869), (976, 27434189)),
                  17: ((975, 8052353), (1133, 10873601))}
        self.assertEqual(gcd(*groups), 1)
        for q, entries in groups.items():
            self.assertTrue(prime(q) and m < q <= length and q % 577)
            self.assertGreater(2*((k+q-2)//(q-1)), k//288)
            self.assertIn(entries[0][0], block)
            self.assertEqual(len({p for _, p in entries}), t)
            for i, p in entries:
                self.assertTrue(10000 < f*i <= u and prime(p) and p > v)
                self.assertEqual((f*i)**2+1, p*q)
        # Each choice of one prime misses a cofactor. Both primes cover the pair.
        for c in groups:
            self.assertEqual(sum(q % c == 0 for q in groups), 1)
        self.assertTrue(all(any(q % c == 0 for c in groups) for q in groups))

    def test_second_list_must_cover_the_surviving_prime(self):
        for x, q, r in ((310, 17, 5), (54, 1, 1)):
            self.assertEqual(gcd(q, r), 1)
            self.assertTrue(prime((x*x+1)//q))
            self.assertTrue(prime(((x+2)**2+1)//r))
            self.assertTrue(q % 13 and r % 13)
            self.assertNotEqual(q % 5, 0)
            self.assertEqual(prime(x*x+1), q == 1)
            if q != 1:
                self.assertEqual(q, 17)
                self.assertNotIn(q, {5, 13})


class TenMultiplierExamples(unittest.TestCase):
    def test_each_position_of_five_passes_one_reading(self):
        for p, s, square, total in ((3, 5, 11, 798), (11, 3221, 5, 99882)):
            a = p**4
            m = s*square**2
            self.assertTrue(prime(p) and prime(s) and s % 4 == 1)
            self.assertEqual(gcd(a, m), 1)
            self.assertEqual(m, 5*sum(divisors(a)))
            self.assertEqual(sum(divisors(m)), total)
            self.assertNotEqual(total, 10*a)

    def test_odd_and_even_floors(self):
        values = [v for v in range(1, 61) if v > 9 and v != 10
                  and v % 4 and not prime(v)]
        self.assertEqual(min(v for v in values if v % 2 == 0), 14)
        self.assertEqual(min(v for v in values if v % 2 == 1), 15)
        # Each of the three exclusions matters at the lower edge.
        self.assertEqual([v for v in range(10, 14) if prime(v)], [11, 13])
        self.assertEqual([v for v in range(10, 14) if v % 4 == 0], [12])
        self.assertFalse(prime(10))


class CommonShiftExamples(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.width, cls.copies, cls.band = 4, 2, 39
        cls.end = cls.width*cls.copies*cls.band
        cls.cutoff = cls.width*cls.copies*cls.end
        cls.scan = range(1, cls.end//2+1)
        # Solve z = p mod p² once for every prime in the entire even scan.
        primes = {p for j in cls.scan for p in powers((2*j)**2+1)}
        z, step = 0, 1
        for p in sorted(primes):
            z += step*((p-z)*pow(step, -1, p*p) % (p*p))
            step *= p*p
        cls.z, cls.primes = z, primes

    def test_same_shift_hits_one_row_for_each_product(self):
        self.assertTrue(all(self.z % (p*p) == p for p in self.primes))
        for q, xs in ((1, (54, 56)), (5, (152, 158)), (17, (234, 276))):
            marks = [(x*x+1)//q for x in xs]
            self.assertEqual(len(set(marks)), self.copies)
            for x, p in zip(xs, marks):
                self.assertEqual(p*q, x*x+1)
                self.assertTrue(p in self.primes and p > self.cutoff)
            modulus = prod(marks)**2
            hits = []
            for t in range(self.band+1):
                factor = (2+self.z*t) % modulus
                residue = prod((factor*j)**2+1 for j in self.scan) % modulus
                if not residue:
                    hits.append(t)
                for p in marks:
                    self.assertEqual(residue % (p*p) == 0, t == q)
            self.assertEqual(hits, [q])

    def test_two_directions_and_no_direction_on_the_same_scan(self):
        for x, q, h in ((54, 1, 1), (150, 1, 5), (158, 5, 1), (310, 17, 5)):
            self.assertEqual(gcd(q, h), 1)
            self.assertEqual(x % self.width, 2)
            self.assertLessEqual(x+2, self.end)
            for a, t, s in ((x, q, h), (x+2, h, q)):
                p, rem = divmod(a*a+1, t)
                self.assertTrue(not rem and p in self.primes and p > self.cutoff)
                hits = []
                for b in range(self.band+1):
                    factor = (2+self.z*b) % (p*p)
                    if prod((factor*j)**2+1 for j in self.scan) % (p*p) == 0:
                        hits.append(b)
                self.assertEqual(hits, [t])
                self.assertEqual(s % t == 0, prime(a*a+1))
                self.assertEqual(s % t == 0, p**3 == (a*a+1)**3)


class SpanExamples(unittest.TestCase):
    def test_half_length_and_the_two_quotients(self):
        # The square reading and full-length split can hold together.
        # The residual bound fails after removing any one prime power.
        s, p, j = 59, 3541, 59
        self.assertTrue(prime(s) and prime(p))
        self.assertEqual(sum(divisors(s*s)), p)
        half = sum(p**i for i in range(j))
        full = sum(p**i for i in range(2*j))
        self.assertEqual(full, half*(p**j+1))
        self.assertEqual((p % 4, full % 4, j % 2), (1, 2, 1))
        self.assertEqual((pow(p, j, s), half % s), (1, 0))
        i, t = half//s, (p**j+1)//2
        self.assertEqual(s*full//2, s*s*i*t)
        self.assertEqual(gcd(i, t), 1)
        self.assertTrue(j*j < i <= t)
        for q in (7, 11, 23):
            self.assertTrue(prime(q) and t % q == 0)
            rest = i*t
            while rest % q == 0:
                rest //= q
            self.assertGreaterEqual(rest, i)
            self.assertNotEqual(j*j % rest, 0)

    def test_length_and_growth_requirements(self):
        for p in (3, 5, 7, 13, 17, 31):
            for length in range(1, 21):
                reading = sum(p**i for i in range(length))
                self.assertEqual(reading % 4 == 2, p % 4 == 1 and length % 4 == 2)
        for j in range(5, 31):
            self.assertLess(j**4, 12**(j-2))
            self.assertLessEqual((j+1)**4, 4*j**4)
        self.assertGreater(5**4, 7**3)
        self.assertGreater(3**4, 12)


class SpaceExamples(unittest.TestCase):
    def test_gap_product_survives_a_pivot(self):
        from itertools import combinations
        f, width, end = 12, 4, 78476
        self.assertTrue(all(f % i == 0 for i in range(1, width+1)))
        rows = {78473: (377, (11253, 11630, 12355)),
                78474: (2885, (30579, 32891, 36349)),
                78475: (29, (3075, 3160, 3162)),
                78476: (65, (4519, 4571, 4646))}
        self.assertEqual(set(rows), set(range(end-width+1, end+1)))
        marks = set()
        for a, (q, others) in rows.items():
            self.assertTrue(width < q <= end//width)
            for i in (a, *others):
                p, rem = divmod((f*i)**2+1, q)
                self.assertTrue(0 < i <= end and rem == 0)
                self.assertTrue(p > f*f*width*end and prime(p))
                marks.add(p)
        self.assertEqual(len(marks), 16)

        batch = prod((f//2*i)**2+1 for i in range(1, width+1))
        shared = {}
        for a, b in combinations(rows, 2):
            c = gcd(rows[a][0], rows[b][0])
            self.assertEqual((a+b) % c, 0)
            self.assertEqual(((f//2*(b-a))**2+1) % c, 0)
            self.assertEqual(batch % c, 0)
            if c > 1:
                shared[a, b] = c
        self.assertEqual(shared, {(78473, 78475): 29, (78473, 78476): 13,
                                  (78474, 78476): 5})
        removed = prod(c for pair, c in shared.items() if 78473 in pair)
        self.assertGreater(removed, width**2)
        self.assertEqual(batch % removed, 0)
        self.assertEqual((batch//removed) % shared[78474, 78476], 0)
        self.assertEqual(gcd(rows[78474][0], rows[78475][0]), 1)

    def test_uncovered_gap_can_lose_the_shared_divisor(self):
        f, a, b = 2, 1, 6
        c = gcd((f*a)**2+1, (f*b)**2+1)
        self.assertEqual(c, 5)
        self.assertNotEqual(f % (b-a), 0)
        self.assertNotEqual(((f//2*(b-a))**2+1) % c, 0)


class PrimeScaleExamples(unittest.TestCase):
    def test_strict_length_comparison(self):
        for length in range(25, 100):
            self.assertLess(4*length**3, 2**(length-1))
            self.assertLessEqual((length+1)**3, 2*length**3)
            for s in (5, 7):
                if s*s <= length:
                    for p in (5, 13):
                        self.assertLess(4*p*(s*length)**4, p**(length-1))

    def test_full_square_gives_a_new_check(self):
        # Eleven gives two primes. Seventeen gives one with the wrong class.
        for s in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
            self.assertTrue(prime(s))
            a = sum(divisors(s*s))
            self.assertEqual(a, s*s+s+1)
            self.assertEqual(gcd(s, a), 1)
            for p in powers(a):
                if p != 3:
                    self.assertEqual((pow(s, 3, p), s % p == 1, p % 3), (1, False, 1))
        self.assertEqual(powers(sum(divisors(11**2))), {7: 1, 19: 1})
        self.assertEqual(powers(sum(divisors(17**2))), {307: 1})
        self.assertNotEqual(307 % 4, 1)


class NestedExamples(unittest.TestCase):
    @staticmethod
    def dodges(cofactors, size):
        from itertools import combinations
        # Only nonunit divisors of some positive cofactor can remove a mark.
        choices = {d for q in cofactors for d in divisors(q) if d > 1}
        return all(any(all(q % d for d in blocked) for q in cofactors)
                   for k in range(size+1) for blocked in combinations(choices, k))

    def test_same_indices_in_the_block_and_the_long_scan(self):
        # Three marks in a block. Each one's cofactor occurs at three marks.
        h, f, width, length = 3, 12, 4, 300
        k = width*length
        v = f*width*f*k
        self.assertEqual(v, 691200)
        self.assertTrue(all(f % d == 0 for d in range(1, width+1)))
        norms = {i: (f*i)**2+1 for i in range(1, k+1)}
        rows = {}
        for q, indices in ((97, (952, 988, 1085)), (25, (386, 461, 1086)),
                           (13, (265, 853, 1087)), (1, (72, 78, 1088)),
                           (5, (156, 169, 854)), (85, (674, 776, 856))):
            self.assertLessEqual(q, length)
            self.assertEqual(len(set(indices)), h)
            for i in indices:
                p, remainder = divmod(norms[i], q)
                self.assertTrue(remainder == 0 and prime(p) and p > v)
                self.assertEqual([j for j, n in norms.items() if n % p == 0], [i])
                self.assertEqual([r for r in powers(norms[i]) if r > v], [p])
                rows[i] = q

        def block(indices):
            self.assertEqual(len({(i-1)//width for i in indices}), 1)
            qs = tuple(rows[i] for i in indices)
            self.assertEqual(gcd(*qs), 1)
            return qs

        sparse = block((1085, 1086, 1087))
        self.assertEqual(sparse, (97, 25, 13))
        self.assertTrue(self.dodges(sparse, h-1))
        self.assertFalse(self.dodges(sparse, h))
        self.assertTrue(all(any(q % d == 0 for d in (97, 5, 13)) for q in sparse))
        self.assertNotIn(1, sparse)

        # Five removes two marks at once. The pair of indices sums to a multiple of five.
        shared = block((853, 854, 856))
        self.assertEqual(shared, (13, 5, 85))
        self.assertEqual((854+856) % gcd(shared[1], shared[2]), 0)
        self.assertTrue(self.dodges(shared, 1))
        self.assertFalse(self.dodges(shared, 2))
        unit = block((1086, 1087, 1088))
        self.assertIn(1, unit)
        self.assertTrue(self.dodges(unit, h))


class MultiplierNineExamples(unittest.TestCase):
    def test_nine_times_the_first_reading_can_be_twice_an_odd_square(self):
        for p, m, exponent in ((97, 441, 2), (17, 81, 4), (4049, 18225, 6)):
            self.assertTrue(prime(p) and p % 4 == 1)
            self.assertEqual(2*m, 9*sum(divisors(p)))
            self.assertEqual((isqrt(m)**2, m % 2, gcd(m, p)), (m, 1, 1))
            self.assertEqual(powers(m)[3], exponent)
            self.assertNotEqual(sum(divisors(m)), 9*p)
        # A full nine would require p=13 and twice a square congruent to one.
        self.assertEqual(sum(divisors(9)), 13)
        self.assertFalse(any(2*x*x % 13 == 1 for x in range(13)))
        self.assertEqual(pow(2, 6, 13), 12)
        self.assertEqual(sum(divisors(81)), 11**2)
        self.assertEqual(11 % 4, 3)

    def test_nine_times_a_coprime_count_in_the_second_reading(self):
        # The mixed squares supply distinct primes after removing their threes.
        m, a = (3*7*31)**2, 13*19*331
        self.assertEqual(gcd(m, a), 1)
        self.assertEqual([sum(divisors(x*x)) for x in (3, 7, 31)], [13, 3*19, 3*331])
        self.assertEqual(sum(divisors(m)), 9*a)
        self.assertEqual(len(powers(a)), 3)
        self.assertNotEqual(2*m, 9*sum(divisors(a)))

    def test_three_copies_in_the_length(self):
        p = sum(divisors(3**6))
        self.assertEqual(p, 1093)
        self.assertTrue(prime(p) and p % 4 == 1)
        self.assertEqual(next(j for j in range(1, 82) if pow(p, j, 81) == 1), 27)
        for length in (54, 162):
            b = (p**length-1)//(p-1)
            self.assertEqual(pow(p, length, 81), 1)
            self.assertEqual((length//2) % 27, 0)
            # The return alone does not put all four copies in the reading.
            self.assertEqual(b % 81 == 0, length == 162)
            c = (9*length)**2
            self.assertLessEqual(4*c, 2**(length//2))
            self.assertLess((4*p*c)**3*(4*c), p**(length-1))

    def test_both_positions_of_the_smaller_reading(self):
        q, p = 13, 61
        small = sum(divisors(q*q))
        self.assertEqual(small, 3*p)
        for y, side in ((379, 0), (1999, 1)):
            self.assertTrue(prime(y) and y % 3 == 1)
            large = y*y+y+1
            factors = (y-q, y+q+1)
            self.assertEqual(large-small, prod(factors))
            self.assertEqual([i for i, z in enumerate(factors) if z % small == 0], [side])
            self.assertLessEqual(q*q, y)
            # Divisibility does not give two pure powers after removing three.
            self.assertNotEqual(set(powers(large//3)), {p})

    def test_five_times_the_square_is_stronger(self):
        n = 3**4*5*7*11
        blocks = powers(n)
        self.assertTrue(all(4*p**3 < n for p in blocks))
        self.assertTrue(all(9*(p**k)**2 < 2*n for p, k in blocks.items()))
        self.assertGreater(5*(3**4)**2, n)
        self.assertNotEqual(sum(divisors(n)), 2*n)


class NinefoldExamples(unittest.TestCase):
    def test_one_three_per_mixed_square(self):
        seen = 0
        for q in range(7, 400):
            if q % 3 != 1 or not prime(q):
                continue
            s = q*q+q+1
            self.assertEqual(powers(s)[3], 1)
            r = s//3
            if prime(r):
                seen += 1
                self.assertNotEqual((12*(q-1)-3) % r, 0)
                self.assertEqual((q+14) % 3, 0)
                self.assertLess(q+14, s)
        self.assertGreater(seen, 1)

    def test_ninefold_inputs_pass_the_first_scan(self):
        r = 59
        a = r*r
        p = sum(divisors(a))
        self.assertTrue(prime(p))
        x = (p+1)//2
        self.assertEqual(x % r, 1)
        self.assertEqual(2*(x-1) % a, r)
        self.assertEqual(9*x % 2, 1)
        self.assertEqual(gcd(9*x, a), 1)
        self.assertNotEqual(sum(divisors(9*x)), 9*a)


class FourCubeExamples(unittest.TestCase):
    def test_eleven_copies_fail_the_square_test_at_three(self):
        for k in (2, 6, 12):
            a = 3**k
            p = sum(3**i for i in range(k+1))
            self.assertTrue(prime(p))
            x, v = (p+1)//2, 11*a
            c = 11*x
            self.assertEqual(x % 3, 1)
            self.assertEqual(c % 3, 2)
            self.assertNotEqual(isqrt(c)**2, c)
            self.assertEqual(gcd(c, a), 1)
            self.assertEqual(2*a*c, (p+1)*v)
            self.assertTrue(7*p < v < 8*p < 12*a)
            reading = prod(sum(q**i for i in range(h+1)) for q, h in powers(c).items())
            self.assertEqual(reading % 2, 0)
            self.assertNotEqual(reading, v)

    def test_two_threes_need_another_copy_in_the_square(self):
        for r in (13, 73, 97):
            a = r*r
            p = sum(divisors(a))//3
            self.assertTrue(prime(p))
            self.assertEqual(sum(divisors(a)), 3*p)
            self.assertEqual(p % 3, 1)
            x, v = (p+1)//2, 3*a
            self.assertEqual(x % 2, 1)
            self.assertEqual(3*v, 9*a)
            self.assertEqual(powers(x*v)[3], 1)
            self.assertNotEqual(isqrt(x*v)**2, x*v)
            self.assertNotEqual(sum(divisors(3*x)), a)

    def test_returning_gap_keeps_the_factor_before_rounding(self):
        # Isolate j+1 = 2r with A = ri. No prime reading is assumed here.
        for r in (5, 7, 11):
            a, j, i = r**4, 2*r-1, r**3
            v = j*i
            gap = (r-1)*v-i
            self.assertEqual(gap, (j-2)*a)
            self.assertEqual(gcd(j-2, r), 1)
            self.assertTrue(a <= v < 2*a)
            self.assertLessEqual(3*a, 2*v)
            self.assertLessEqual(12*a, j*v)
        # The other branch occurs at actual prime factors of power sums.
        for r, k, p in ((3, 4, 11), (11, 6, 45319)):
            a, j = r**k, 4*r-1
            self.assertTrue(prime(p))
            self.assertEqual(sum(r**i for i in range(k+1)), p*j)
            self.assertEqual((p+1) % r, 0)
            v = lcm(j, a//gcd(a, p+1))
            gap = (r-1)*v-v//j
            self.assertEqual(gap % a, 0)
            self.assertTrue(3*a <= gap < (r-1)*v)
            self.assertTrue(8*p*j < 12*a <= j*v)

    def test_all_cube_bounds_can_hold_without_perfection(self):
        # The elevenfold example at A=9 passes every cube bound.
        n = 13*9*77
        self.assertEqual(powers(n), {3: 2, 7: 1, 11: 1, 13: 1})
        self.assertTrue(all(4*p**3 < n for p in powers(n)))
        self.assertEqual(sum(divisors(77)), 96)
        self.assertNotEqual(sum(divisors(n)), 2*n)
        # Even an odd square complement and one exceptional prime do not suffice.
        m = 3**4 * 7**2
        n = 13*m
        self.assertEqual(isqrt(m)**2, m)
        self.assertEqual(m, 7*567)
        self.assertLess(8*13, 567)
        self.assertTrue(all(4*p**3 < n for p in powers(n)))
        self.assertNotEqual(sum(divisors(m)), 13*567)
        self.assertNotEqual(sum(divisors(n)), 2*n)


class InsideExamples(unittest.TestCase):
    @staticmethod
    def grid(m):
        # Group ordered pairs by their signed differences.
        return prod((a*a + b*b)**((m-abs(a))*(m-abs(b)))
                    for a in range(1-m, m) for b in range(1-m, m) if a or b)

    def test_grid_multiplies_ordered_pairs(self):
        for m in range(1, 7):
            cells = [(a, b) for a in range(m) for b in range(m)]
            self.assertEqual(self.grid(m), prod((a-c)**2 + (b-d)**2
                             for a, b in cells for c, d in cells if (a, b) != (c, d)))

    def test_same_mark_on_two_sides(self):
        m = 4
        w = self.grid(m)
        for x, p, q in ((14, 197, 1), (28, 157, 5)):
            n = x*x + 1
            self.assertGreater(n, 0)
            self.assertEqual(n, p*q)
            self.assertTrue(prime(p))
            self.assertLessEqual(x, 2*m*m)
            self.assertGreater(p, 8*m*m)
            self.assertLessEqual(4*q, x)
            self.assertTrue(w % p)
            self.assertEqual(gcd(w, n), q)
            # One zero distance modulo p suffices, in either order.
            missing = all((a*a+b*b) % p for a in range(x) for b in range(x) if a or b)
            self.assertEqual(missing, q == 1)
            ds = divisors(n)
            self.assertEqual(sum(powers(n).values()), sum(powers(q).values())+1)
            self.assertEqual(missing, sum(powers(n).values()) == 1)
            self.assertEqual(missing, len(ds) == 2)
            self.assertEqual(missing, sum(ds) == n+1)
            self.assertEqual(missing, sum(gcd(n, j) == 1 for j in range(n)) == n-1)
            self.assertEqual(missing, all((w % g == 0) == (x % g == 0) for g in ds))

    def test_scan_includes_repeated_factors_and_earlier_primes(self):
        nonempty, empty = set(), set()
        for m in range(1, 19):
            w = self.grid(m)
            u, rows = 1, set()
            for k in range(m+1):
                x = 2*k
                n = x*x + 1
                if 3*n > 5*m*m:
                    break
                u *= n
                if x >= m:
                    if prime(n):
                        rows.add(n)
                        self.assertTrue(w % n)
                    else:
                        self.assertEqual(w % (n**(2*m*m)), 0)
                    (nonempty if rows else empty).add((m, x))
                rem = u // gcd(w, u)
                self.assertEqual(set(powers(rem)), rows)
                self.assertEqual(gcd(w, rem), 1)
                self.assertEqual(bool(w % u), bool(rows))
        self.assertIn((7, 8), empty)
        self.assertIn((14, 18), nonempty)  # 197, 257 and 325 = 5²·13

    def test_outer_window_at_first_mark(self):
        seen = set()
        for m in range(2, 14):
            w = self.grid(m)
            for x in range(2, 2*m+1, 2):
                n = x*x+1
                if 2*m*m < n and 2*n <= 5*m*m:
                    for p in powers(n):
                        if p > x:
                            seen.add(p == n)
                            self.assertEqual(bool(w % p), p == n)
                            self.assertEqual(bool(w % (n**(2*m*m))), p == n)
        self.assertEqual(seen, {True, False})


class GridExamples(unittest.TestCase):
    def test_two_readings_can_overlap(self):
        # For p=5 the two labels need not both agree.
        examples = {(1, 2): 1, (2, 1): 1, (5, 0): 2, (1, 1): 0}
        for (a, b), hits in examples.items():
            labels = ((a + 2*b) % 5, (b + 2*a) % 5)
            self.assertEqual(labels.count(0), hits)
            self.assertEqual(powers(a*a + b*b).get(5, 0), hits)
        # Two gives the very same reading twice. One factor cannot pay twice.
        self.assertEqual(((1+1) % 2, (1+1) % 2), (0, 0))
        self.assertNotEqual((1**2+1**2) % 4, 0)

    def test_one_distance_product_for_all_visible_primes(self):
        from collections import Counter
        k = 16
        m = 4*isqrt(k)
        cells = [(a, b) for a in range(m) for b in range(m)]
        size = len(cells)
        distances = Counter((a-c)**2 + (b-d)**2 for a, b in cells for c, d in cells
                            if (a, b) != (c, d))
        self.assertEqual(sum(distances.values()), size*(size-1))
        self.assertGreater(min(distances), 0)
        self.assertLessEqual(max(distances), 2*size)
        w = prod(u**n for u, n in distances.items())
        visible = 1
        for p, root in ((5, 2), (13, 5)):
            v = powers(factorial(k))[p]
            visible *= p**v
            self.assertLessEqual(p*(12*v+1), size)
            hits = 0
            for s, t in ((1, root), (root, 1)):
                bins = Counter((s*a + t*b) % p for a, b in cells)
                agreements = sum(n*(n-1) for n in bins.values())
                self.assertGreaterEqual(agreements, size*12*v)
                hits += agreements
            self.assertEqual(w % p**hits, 0)
        self.assertEqual(w % visible**(24*size), 0)
        self.assertLessEqual(w, (2*size)**(size**2))
        self.assertLessEqual(visible**3, (32*k)**(2*k))

    def test_classification_and_factorial_tally(self):
        for k in range(1, 70):
            a, y, v = 1, 1, 1
            for p, exponent in powers(factorial(k)).items():
                j = k//p
                self.assertEqual(exponent, j + powers(factorial(j)).get(p, 0))
                self.assertLessEqual((p-1)*exponent, k)
                if p == 2:
                    y *= p**exponent
                elif any((r*r+1) % p == 0 for r in range(p)):
                    self.assertGreaterEqual(p, 5)
                    self.assertLessEqual(p*(12*exponent+1), 16*k)
                    v *= p**exponent
                else:
                    a *= p**exponent
            self.assertEqual(a*y*v, factorial(k))
            self.assertLessEqual(y, 2**k)
            self.assertTrue(all(gcd(a, r*r+1) == 1 for r in range(2*k)))
            if isqrt(k)**2 == k:
                self.assertLessEqual(v**3, (32*k)**(2*k))
            if k % 4 == 0 and isqrt(k//4)**2 == k//4:
                b = k//4
                self.assertLessEqual(b**b, a**3 * (2**12 * 128**8)**b)

    def test_same_endpoint_does_not_decide_exact_return(self):
        step, ratio, k = 2, 2, 6
        end = ratio*step*k
        for j, p, q in ((5, 101, 1), (6, 29, 5)):
            x = step*j
            n = x*x+1
            self.assertTrue(prime(p))
            self.assertEqual(p*q, n)
            self.assertGreater(p, end)
            self.assertLessEqual(ratio*q, x)
            self.assertTrue(all(c % p for c in range(1, end+1)))
            self.assertEqual(p**3 == n**3, q == 1)
            self.assertEqual(prime(n), q == 1)
        # Small endpoints need not work, even at the smallest step.
        self.assertLessEqual(max(powers(2**2+1).keys() | powers(4**2+1).keys()), 6*2*2)


class SevenfoldExamples(unittest.TestCase):
    def test_nonunit_multiplier_covers_nine_powers(self):
        hits = set()
        for r in (3, 5, 7, 11, 13, 17, 19):
            for k in (2, 4, 6, 8):
                a = r**k
                b = sum(r**h for h in range(k+1))
                for p in powers(b):
                    j = b//p
                    if j == 1:
                        continue
                    # Least v satisfying j | v and A | (p+1)v.
                    v = lcm(j, a//gcd(a, p+1))
                    hits.add((p+1) % r == 0)
                    if (p+1) % r:
                        self.assertEqual(v % a, 0)
                        self.assertGreaterEqual(v, 3*a)
                    else:
                        gap = (r-1)*v-v//j
                        self.assertEqual(gap % a, 0)
                        self.assertGreaterEqual(gap, 3*a)
                        self.assertEqual((j+1) % r, 0)
                        self.assertTrue(j >= 3*(r-1) or j+1 == 2*r)
                    self.assertLessEqual(9*a, j*v)
                    self.assertLess(6*p, v)
        self.assertEqual(hits, {False, True})

    def test_gap_factor_at_j_plus_one_equal_to_twice_r(self):
        # Isolate the gap calculation. These j need not divide the first sum.
        for r in (5, 7, 11, 13):
            a, j, i = r*r, 2*r-1, r
            v = j*i
            gap = (r-1)*v-i
            self.assertEqual(gap, (j-2)*r*i)
            self.assertEqual(gcd(j-2, r), 1)
            self.assertEqual(gap % a, 0)
            self.assertEqual(r*i % a, 0)
            self.assertNotEqual(v % a, 0)
            self.assertLessEqual(9*a, j*v)
        # At r=3 the cancelled factor itself contains three.
        r, a, j, i = 3, 9, 5, 1
        self.assertEqual((r-1)*j*i-i, a)
        self.assertNotEqual(r*i % a, 0)
        self.assertNotEqual(sum(divisors(a)) % j, 0)

    def test_sevenfold_comparison_requires_the_second_scan(self):
        for r, k, passes in ((3, 2, False), (13, 4, True)):
            a = r**k
            p = sum(r**h for h in range(k+1))
            x, v = (p+1)//2, 7*a
            self.assertTrue(prime(p))
            self.assertEqual(x % 2, 1)
            self.assertEqual(gcd(r, 7*x), 1)
            self.assertEqual(6*p < v, passes)
            self.assertEqual(3*p**3 < p*x*v, passes)
            self.assertNotEqual(sum(divisors(7*x)), v)
        self.assertEqual(sum(divisors(49)), 57)


class FivefoldExamples(unittest.TestCase):
    def test_fivefold_return_with_prime_first_sum(self):
        seen = 0
        for r in filter(prime, range(3, 35, 2)):
            for k in (2, 4):
                a = r**k
                p = sum(r**i for i in range(k+1))
                x = (p+1)//2
                if not prime(p) or x % 2 == 0:
                    continue
                seen += 1
                self.assertEqual((2*(x-1)-r) % (r*r), 0)
                for factor in (1, 3, 5):
                    if gcd(r, factor*x) == 1:
                        self.assertNotEqual(sum(divisors(factor*x)), factor*a)
        self.assertGreater(seen, 1)

    def test_first_scan_does_not_force_the_second(self):
        # A = 9 has prime sum 13. The last comparison excludes 5A.
        self.assertEqual(sum(divisors(9)), 13)
        self.assertEqual(sum(divisors(5*7)), 48)
        self.assertNotEqual(48, 5*9)


class SplitCoverExamples(unittest.TestCase):
    def test_one_gap_at_every_split(self):
        m = c = 1
        for n in range(1, 66):
            if n > m:
                c *= factorial(2*m) // factorial(m)**2
                m *= 2
            self.assertTrue(n <= m <= 2*n)
            self.assertLessEqual(c, 2**(2*m))
            for i in range(1, m+1):
                self.assertEqual(c * factorial(i-1) * factorial(m-i) % factorial(m), 0)
                self.assertEqual(c % i, 0)

    def test_cube_absorbs_even_and_odd_powers(self):
        for n in range(1, 65):
            c = lcm(*range(1, n+1))
            for p in range(1, n+1):
                for i in range((n*n).bit_length()):
                    if p**i <= n*n:
                        self.assertEqual(c**3 % p**i, 0)
        # At n = 3 the square of a common multiple can miss the power 8.
        self.assertNotEqual(lcm(1, 2, 3)**2 % 8, 0)


class WideInputExamples(unittest.TestCase):
    def test_opposite_displacements_keep_the_whole_cofactor(self):
        for g, b, j, q in ((1, 3, 3, 1), (2, 2, 4, 1), (3, 2, 13, 5),
                           (2, 2, 58, 25), (5, 3, 734, 221)):
            d = 2*g
            x = d*j
            n = x*x+1
            p = n // q
            self.assertEqual(p*q, n)
            self.assertTrue(prime(p))
            self.assertGreater(p, d*b*x)
            self.assertLessEqual(b*q, j)
            y = d*(j % q)
            self.assertLess(b*y, x)
            self.assertEqual(gcd(n, x-y), q)
            self.assertEqual(gcd(n, x+y), 1)
            self.assertEqual(gcd(n, y*y+1), q)
            self.assertEqual(y == 0, prime(n))
            for i in range(0, x, 2):
                self.assertEqual((y*y+1) % gcd(n, i*i+1), 0)

    def test_a_first_mark_alone_can_repeat_the_input(self):
        x, p, q = 8, 13, 5
        self.assertEqual(x*x+1, p*q)
        self.assertTrue(x < p < 2*x)
        y = 2*((x//2) % q)
        self.assertEqual(y, x)
        self.assertNotEqual(gcd(x*x+1, x-y), q)


class DualMotionExamples(unittest.TestCase):
    def test_column_and_reflected_partner_at_the_same_mark(self):
        from fractions import Fraction
        for x in range(22):
            n = x*x + 1
            compact = (1 + x*x)**3
            partner = Fraction(1, (1 - (-x)*x)**3)
            for p in range(1, n+3):
                self.assertEqual(p**3 == compact, p == n)
                self.assertEqual(partner*p**3 == 1, p == n)

    def test_strict_image_and_whole_image(self):
        row = 7
        for x, p in ((8, 13), (10, 101)):
            n = x*x + 1
            self.assertTrue(prime(p))
            self.assertEqual(n % p, 0)
            self.assertTrue(all((t*t + 1) % p for t in range(0, x, 2)))
            self.assertTrue(row % n and row % p)
            self.assertEqual(prime(n), p == n)
            self.assertEqual(p % n == 0, x == 10)
        self.assertEqual(65**3, 274625)
        self.assertEqual(13**3, 2197)
        self.assertEqual((2-1j)*(3+2j), 8+1j)
        self.assertEqual((66+5, 66+13), (71, 79))

    def test_diamond_at_first_encounter(self):
        for x in range(2, 402, 2):
            n = x*x + 1
            for p in powers(n):
                if p <= x:
                    continue
                q = n // p
                self.assertLessEqual(q, x)
                self.assertNotEqual(q % p, 0)
                for shift in (-2, 0, 5):
                    offsets = [(p+shift)*(r+shift) + 1+2*shift for r in powers(q)]
                    self.assertEqual(all(a+p == a+r for a, r in zip(offsets, powers(q))), n == p)
                    self.assertEqual(bool(offsets), p != n)

    def test_one_common_row_excludes_every_earlier_return(self):
        for m in range(10):
            row = lcm(*range(1, m*m+2))
            self.assertTrue(all(row % (x*x+1) == 0 for x in range(m+1)))
            x = next(x for x in range(1, 21) if prime(x*x+1) and row % (x*x+1))
            self.assertGreater(x, m)


class PairedFactorExamples(unittest.TestCase):
    @staticmethod
    def unavailable(v):
        return prod(p**s for p, s in powers(v).items() if p % 4 == 3)

    def test_odd_half_shift_after_dividing_out_a_common_factor(self):
        for q in range(1, 22, 2):
            for x in range(1, 32, 2):
                y = x + 2*q
                for a in divisors(gcd(x, q)):
                    if self.unavailable(a) != a:
                        continue
                    self.assertEqual({(x//a) % 4, (y//a) % 4}, {1, 3})
                    self.assertGreaterEqual(self.unavailable(x*y), 2*a*a)
        self.assertEqual(self.unavailable(1*5), 1)

    def test_paired_blocks_and_last_trail(self):
        for k, a in ((1, 1), (3, 3), (5, 7), (5, 9)):
            self.assertEqual(factorial(2*k) % a, 0)
            z = 2*k*a
            n = k*(2*a+1)
            for b in range(0, z, 2*k):
                left = prod(range(b+1, b+2*k+1))
                right = prod(range(b+z+1, b+z+2*k+1))
                self.assertEqual(left % a, 0)
                self.assertGreaterEqual(self.unavailable(left*right), a*a*2**k)
            gained = self.unavailable(factorial(2*n))
            self.assertGreaterEqual(gained, a**(2*a+1) * 2**(k*a))

    def test_product_and_peak_comparison(self):
        for h, k in enumerate((1, 3, 21)):
            b = factorial(2*k)
            a = self.unavailable(b)
            self.assertGreaterEqual(a**3, 2**(h*k))
            returns = [(2*j)**2+1 for j in range(1, k+1)]
            total = prod(returns)
            peaks = lcm(*returns)
            self.assertEqual(gcd(a, total), 1)
            self.assertLessEqual(b, total)
            self.assertEqual(b*peaks % (total*a), 0)
            self.assertGreaterEqual(peaks, a)
            for y in (1, 2, a-1):
                if 0 < y < a:
                    self.assertTrue(any(y % (p**i) for r in returns for p, i in powers(r).items()))

    def test_five_case_and_stronger_cube_comparison(self):
        for r in (3, 5, 7, 11, 13, 17, 19, 23, 31):
            for k in (2, 4, 6):
                a = r**k
                reading = sum(r**i for i in range(k+1))
                self.assertLess(2*reading, 3*a)
                if r >= 5:
                    self.assertLess(4*reading, 5*a)
                if prime(reading):
                    for v in (5*a, 7*a):
                        p = reading
                        n = p*((p+1)//2)*v
                        if r >= 5 or v >= 6*a:
                            self.assertLess(4*p, v)
                            self.assertLess(2*p**3, n)
        # At r = 3, the inequality can fail before imposing the second reading.
        self.assertGreater(4*13, 5*9)
        self.assertEqual(sum(divisors(5*7)), 48)
        self.assertNotEqual(sum(divisors(5*7)), 5*9)
        self.assertEqual(sum(divisors(5*1401)), 11232)
        self.assertNotEqual(sum(divisors(5*1401)), 5*7**4)

class CoverExamples(unittest.TestCase):
    def test_prime_missing_from_both_products(self):
        g, h, m = 12, 2, 3000
        short = prod((2*j)**2 + 1 for j in range(1, h+1))
        long = prod((2*g*j)**2 + 1 for j in range(1, m+1))
        ceiling = (2*g*m)**2 + 1
        self.assertLessEqual(ceiling, g**g)
        self.assertLess((short * ceiling**h)**(g*g), g**m)
        for rows in ([], [577], [577, 2305], [ceiling], [577, ceiling]):
            self.assertLessEqual(prod(rows), ceiling**h)
            both = short * prod(rows)
            self.assertLess(both**(g*g), g**m)
            self.assertLessEqual(g**m * factorial(2*m), long)
            missing = long // gcd(long, factorial(2*m) * both**(g*g))
            self.assertGreater(missing, 1)
            self.assertEqual(gcd(missing, both), 1)
        self.assertEqual(gcd(0, long), long)

    def test_freshness_alone_does_not_force_agreement(self):
        # This small example checks the cut, independent of the scan sizes.
        b, g, h, m = 3, 6, 23, 7
        end = 2*g*m
        self.assertLess(end*g, h*h)
        short = set().union(*(powers(y*y+1) for y in range(2, 2*h+1, 2)))
        long = set().union(*(powers(y*y+1) for y in range(2*g, end+1, 2*g)))
        first = []
        for p in long - short:
            y = next(y for y in range(2, end+1, 2) if (y*y+1) % p == 0)
            self.assertTrue(2*h < y <= end and y < p)
            first.append((y, p, (y*y+1)//p))
        self.assertEqual(sorted(first), [(48, 461, 5), (50, 61, 41),
                                         (60, 277, 13), (84, 7057, 1)])
        survivors = [(y, p, q) for y, p, q in first if (end*end+1) % p]
        self.assertEqual(len(survivors), 3)
        self.assertTrue(all(q > b for y, p, q in survivors))
        self.assertEqual([y for y, p, q in survivors if 461*277 % p], [50])
        self.assertNotEqual(50 % (2*g), 0)
        self.assertEqual(72, 2*61-50)


class MixedExamples(unittest.TestCase):
    def test_mixed_and_pure_readings_need_one_prime(self):
        self.assertEqual(sum(divisors(7**2)), 3*19)
        self.assertEqual(pow(7, 3, 19), 1)
        self.assertEqual(sum(divisors(3**2)), 13)
        self.assertEqual(sum(divisors(7**2 * 3**2)), 3*19*13)
        self.assertEqual(22**2 + 22 + 1, 3*13**2)
        self.assertFalse(prime(22))
        self.assertEqual(sum(divisors(22**2)), 931)

    def test_three_copies_need_the_second_reading(self):
        a = 7**4
        p = sum(divisors(a))
        self.assertTrue(prime(p))
        x = (p+1)//2
        self.assertEqual((p, x, 3*a), (2801, 1401, 7203))
        self.assertLess(3*(3*a), 10*p)
        self.assertEqual(sum(divisors(3*x)), 6084)
        self.assertNotEqual(sum(divisors(3*x)), 3*a)
        self.assertGreater(3*(5*a), 10*p)

    def test_correction_at_three(self):
        r = 13
        p = sum(divisors(r**4))
        self.assertTrue(prime(p))
        x = (p+1)//2
        self.assertEqual((p, x, 2*(x-1)//r % r), (30941, 15471, 1))
        self.assertEqual(x % 3, 0)
        h = x//3
        self.assertEqual(next(k for k in range(1, 170) if pow(h, k, r*r) == 1), 39)
        self.assertEqual(pow(191, 3, r*r), 1)
        other = 3*191
        self.assertEqual(other % r, 1)
        self.assertEqual(2*(other-1)//r % r, 10)


class ScanExamples(unittest.TestCase):
    def test_peak_power_and_both_orientations(self):
        for d in range(1, 13):
            rows = [powers((d*j)**2 + 1) for j in range(1, 18)]
            for m in range(1, 18):
                for p in set().union(*rows[:m]):
                    orders = [row.get(p, 0) for row in rows[:m]]
                    peak = max(orders)
                    for k, order in enumerate(orders, 1):
                        if order != peak:
                            continue
                        self.assertNotEqual(d % p, 0)
                        for j, exp in enumerate(orders, 1):
                            if j != k:
                                self.assertEqual((j*j - k*k) % p**exp, 0)
                    self.assertEqual((factorial(2*m) * p**peak) % p**sum(orders), 0)
        # At stride 1 the opposite roots 2 and 3 cost a second 5.
        self.assertNotEqual(factorial(3) * 5 % 25, 0)
        self.assertEqual(prod(j*j+1 for j in (1, 2, 3)) % 25, 0)
        # At stride 2 the peak at j = 9 contains the full square.
        u = prod((2*j)**2 + 1 for j in range(1, 10))
        self.assertEqual(u % 5**5, 0)
        self.assertNotEqual(factorial(18) * 5 % 5**5, 0)
        self.assertEqual(factorial(18) * 25 % 5**5, 0)

    def test_missing_power_selects_a_new_prime(self):
        g, h, m = 12, 2, 300
        z = g*g
        s = prod((2*j)**2 + 1 for j in range(1, h+1))
        rows = [(2*g*j)**2 + 1 for j in range(1, m+1)]
        u = prod(rows)
        self.assertLessEqual(rows[-1], g**g)
        self.assertLess(s**z, g**m)
        self.assertLessEqual(g**m * factorial(2*m), u)
        cap = factorial(2*m) * s**z
        missing = u // gcd(u, cap)
        self.assertGreater(missing, 1)
        self.assertEqual(gcd(s, missing), 1)
        # Divisibility can fail although no prime is missing.
        self.assertNotEqual(6 % 12, 0)
        self.assertEqual(set(powers(6)), set(powers(12)))

    def test_ratio_needs_the_cut(self):
        # Check the two ways to certify the alternative independently.
        large, equal = set(), set()
        for b in range(1, 8):
            g = lcm(*range(1, b+1)) * (b+1)
            for y in range(b+1+(b % 2 == 0), 501, 2):
                n = y*y + 1
                for p in powers(n):
                    if p <= y:
                        continue
                    q = n // p
                    if p*g < (y-1)**2:
                        self.assertGreater(q, b)
                        large.add(b)
                    if y % g == 0 and q <= b:
                        self.assertEqual(p, n)
                        equal.add(b)
        self.assertTrue(large and equal)
        # An arbitrary first mark beyond b need not pass.
        b, y, p = 5, 8, 13
        self.assertGreater(p, y)
        self.assertEqual(y*y+1, p*b)
        self.assertGreater(b, 1)


class CenterExamples(unittest.TestCase):
    @staticmethod
    def rows(x, p):
        return tuple(y*y + 1 for y in (x, 2*p-x, 2*p+x))

    def test_common_image_without_a_prime_hypothesis(self):
        for x in range(0, 122, 2):
            for p in range(x+1, 3*x+31):
                n, left, right = self.rows(x, p)
                self.assertEqual(gcd(n, left, right), gcd(n, p))
        # Both later returns contain ten when x is odd.
        self.assertEqual(self.rows(3, 5), (10, 50, 170))
        self.assertEqual(gcd(*self.rows(3, 5)), 10)
        self.assertEqual(gcd(10, 5), 5)

    def test_one_direction_can_be_misleading(self):
        # An immediate image does contain the three returns in both
        # examples. The original return's own image misses one.
        for x, p, left_works in ((8, 13, True), (28, 157, False)):
            n, left, right = self.rows(x, p)
            self.assertTrue(prime(p))
            self.assertEqual(n, 5*p)
            self.assertEqual(gcd(n, left, right), p)
            self.assertEqual(left % n == 0, left_works)
            self.assertEqual(right % n == 0, not left_works)

    def test_centers_use_their_own_image(self):
        centers = {}
        for x in range(2, 122, 2):
            n = x*x+1
            # Test all three positions directly, without a list of primes.
            found = {p for p in range(x+1, n+1) if all(r % p == 0 for r in self.rows(x, p))}
            self.assertIn(n, found)
            self.assertEqual(len(found) == 1, prime(n))
            for p in powers(n):
                if p > x:
                    self.assertEqual(found, {p*j for j in divisors(n//p)})
            centers[x] = found
        self.assertEqual(centers[10], {101})
        self.assertEqual(centers[8], {13, 65})
        self.assertEqual(centers[18], {25, 65, 325})
        self.assertEqual(centers[32], {41, 205, 1025})

    def test_center_range_and_origin(self):
        # The unit always works if the lower bound on the center is removed.
        self.assertTrue(all(r % 1 == 0 for r in self.rows(2, 1)))
        self.assertEqual([p for p in range(1, 29) if all(r % p == 0 for r in self.rows(0, p))], [1])
        self.assertFalse(prime(1))


class DonorDifferenceExamples(unittest.TestCase):
    def test_returning_difference_is_a_proper_odd_multiple(self):
        cases = 0
        for r in (3, 5, 7, 11, 13, 17, 19, 23):
            for h in (2, 4, 6, 8):
                a = r**h
                b = sum(r**i for i in range(h+1))
                self.assertEqual(b % 2, 1)
                for p in powers(b):
                    j = b//p
                    v = lcm(j, a//gcd(a, p+1))
                    if (p+1) % r == 0:
                        gap = (r-1)*v-v//j
                        self.assertEqual(gap % a, 0)
                        self.assertEqual((gap//a) % 2, 1)
                        self.assertGreaterEqual(gap, 3*a)
                        self.assertLess(gap, j*v)
                        cases += 1
                    if (j, v) != (1, a):
                        self.assertGreaterEqual(j*v, 3*a)
                        self.assertLess(2*p, v)
        self.assertGreater(cases, 0)

    def test_parity_and_exact_exception(self):
        # With an even donor sum the excluded equality is possible.
        a, b, j, i = 3**3, 40, 5, 3
        self.assertEqual(sum(divisors(a)), b)
        self.assertEqual(b % j, 0)
        self.assertEqual((2*j-1)*i, a)
        # At an odd sum the unit case remains a local possibility.
        a, b, j, v = 9, 13, 1, 9
        self.assertEqual(sum(divisors(a)), b)
        self.assertLess(j*v, 3*a)
        self.assertNotEqual(sum(divisors((b+1)//2)), a)
        # Dropping oddness of v allows exactly two copies.
        self.assertEqual(j*(2*v), 2*a)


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

    def test_three_exact_carries(self):
        seen = set()
        for z, r, a, g in ((5, 3, 4, 2), (11, 4, 5, 3), (29, 7, 7, 3),
                           (41, 3, 8, 4), (127, 22, 9, 3)):
            words = {}
            for t in range(z):
                row = [t*pow(r, i, z) % z for i in range(a)]
                word = []
                for i, x in enumerate(row):
                    digit, rem = divmod(2*x + z - row[(i+1) % a] - row[(i+g) % a], z)
                    self.assertEqual(rem, 0)
                    seen.add(digit)
                    word.append(digit)
                self.assertEqual(sum(word), a)
                self.assertNotIn(tuple(word), words)
                words[tuple(word)] = t
            self.assertEqual(len(words), z)
            self.assertLessEqual(z, 3**a)
        self.assertEqual(seen, {0, 1, 2})
        # At the unit all starts have the same carry.
        self.assertEqual({(2*t+5-t-t)//5 for t in range(5)}, {1})

    def test_even_base_forces_incompatible_returns(self):
        for j in range(1, 13):
            r = sum(2**i for i in range(j+1))
            self.assertEqual((r+1) % 4, 0)
            for k in range(0, 19, 2):
                p = sum(r**i for i in range(k+1))
                self.assertEqual((p-1) % (r+1), 0)
                self.assertEqual((p+1) % 4, 2)
        # At odd exponent the divisibility by r+1 can fail.
        self.assertNotEqual((1+7-1) % 8, 0)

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
