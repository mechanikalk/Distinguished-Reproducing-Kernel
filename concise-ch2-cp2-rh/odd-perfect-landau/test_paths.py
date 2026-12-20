"""Exact finite checks of the path and divisor comparisons, independent of Lean."""
from collections import Counter
from itertools import permutations, product
from math import isqrt
import unittest


def multiply(z, w):
    a, b = z
    c, d = w
    return a*c - b*d, a*d + b*c


def norm(z):
    a, b = z
    return a*a + b*b


def divides(w, z):
    a, b = w
    u, v = multiply((a, -b), z)
    return u % norm(w) == v % norm(w) == 0


def quotient(z, w):
    a, b = w
    u, v = multiply((a, -b), z)
    n = norm(w)
    if u % n or v % n:
        raise ValueError("Inexact Gaussian quotient")
    return u // n, v // n


def gaussian_divisors(z):
    # Exactly one representative per unit orbit has a > 0 and b >= 0.
    limit = isqrt(norm(z))
    return [(a, b) for a in range(1, limit + 1) for b in range(limit + 1)
            if divides((a, b), z)]


def scan(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def prefixes(word):
    z = (1, 0)
    values = [1]
    for p in word:
        z = multiply(z, p)
        values.append(norm(z))
    return z, tuple(values)


def transfer(word, shift=0):
    # DIAMOND.md uses two scaled columns with initial flux one.
    u, h, v, g = 1, 1, 0, 1
    for p in word:
        n = norm(p)
        h, g = h + shift*u, g + shift*v
        u, v = n*u + h, n*v + g
    return u - v + g, u


class Paths(unittest.TestCase):
    def test_two_steps_to_a_divisor(self):
        for x in range(1, 45):
            z = (x, 1)
            marks = gaussian_divisors(z)

            def covers(a):
                return [b for b in marks if b != a and divides(a, b) and
                        not any(c != a and c != b and divides(a, c) and divides(c, b)
                                for c in marks)]

            paths = [(g, quotient(u, g), u) for g in covers((1, 0)) for u in covers(g)]
            self.assertEqual(not paths, scan(norm(z)) == [1, norm(z)])
            for g, h, u in paths:
                self.assertEqual(scan(norm(g)), [1, norm(g)])
                self.assertEqual(scan(norm(h)), [1, norm(h)])
                self.assertTrue(divides(u, z))
                for shift in (-2, 0, 1, 4):
                    t, a = transfer((g, h), shift)
                    s, b = transfer((h, g), shift)
                    self.assertEqual(t, s)
                    self.assertEqual((a - t, b - t), (norm(h), norm(g)))
                    self.assertEqual(a == b, norm(g) == norm(h))
            if x == 18:
                self.assertEqual({norm(u) for _, _, u in paths}, {25, 65})
                self.assertTrue(all(norm(u) < norm(z) for _, _, u in paths))
        # At zero the norm is one, and the absence test would give a false positive.
        self.assertEqual(gaussian_divisors((0, 1)), [(1, 0)])

    def test_two_outer_readings(self):
        primes = [(1, 1), (2, -1), (3, 2), (4, 1), (5, 2)]
        for g, h in permutations(primes, 2):
            for word in ((g, h), (g, g, h)):
                with self.subTest(word=word):
                    v = norm(prefixes(word)[0])
                    hits = scan(v)
                    trace, left = transfer(word)
                    other, right = transfer(word[::-1])
                    self.assertEqual(trace, other)
                    self.assertEqual(trace, v + 1)
                    self.assertEqual(left + right, trace + sum(hits))
                    first = set(prefixes(word)[1])
                    last = set(prefixes(word[::-1])[1])
                    self.assertEqual(first & last, {1, v})
                    self.assertEqual(sorted(first | last), hits)

    def test_outer_reading_hypotheses(self):
        g, h = (2, -1), (2, 3)
        trace, left = transfer((g, g, h))
        _, middle = transfer((g, h, g))
        _, right = transfer((h, g, g))
        self.assertEqual((left, middle, right, trace), (404, 396, 356, 326))
        self.assertEqual(left + right - trace, sum(scan(325)))
        self.assertNotEqual(left + middle - trace, sum(scan(325)))
        self.assertNotEqual(left + right - trace, sum(scan(norm((668, 1)))))
        # Swapping equal norm rows or shifting the transfer changes the count.
        for word, shift in (((g, (2, 1)), 0), ((g, g, g), 0), ((g, g, h), 1)):
            t, a = transfer(word, shift)
            _, b = transfer(word[::-1], shift)
            self.assertNotEqual(a + b - t, sum(scan(norm(prefixes(word)[0]))))

    def test_whole_paths_with_blocked_offsets(self):
        # The smallest prime in each product is five. Both paths survive
        # the first four gaps and the first eight positive offset tests.
        g = (2, -1)
        for c, edges, j, x, blocks in (
                (8, (g, (3, 2)), 22, 1438, (719, 3, 1439, 2879, 3, 43, 11, 3, 7)),
                (18, (g, g, (2, 3)), 2, 668, (167, 7, 3, 103, 67, 3, 11, 79, 3))):
            z = (x, 1)
            self.assertEqual(x, c+j*norm((c, 1)))
            self.assertEqual(quotient(z, (c, 1)), (1+j*c, -j))
            for order in permutations(edges):
                product_z, _ = prefixes(order)
                self.assertEqual(product_z, (c, 1))
                self.assertTrue(divides(product_z, z))
            self.assertTrue(all(norm(z) % p for p in (2, 3)))
            self.assertEqual(norm(z) % 5, 0)
            other = 18 if c == 8 else 8
            self.assertFalse(divides((other, 1), z))
            self.assertEqual(len(blocks), 9)
            for t, d in enumerate(blocks):
                self.assertEqual(d % 4, 3)
                self.assertEqual((2*x+t) % d, 0)

    def test_earlier_orientations(self):
        # Compare the same prime count even when the Gaussian factors switch.
        for x, y, p, g in ((8, 2, 5, (2, -1)), (18, 8, 13, (2, 3))):
            self.assertEqual(norm(g), p)
            self.assertTrue(divides(g, (x, 1)))
            self.assertFalse(divides(g, (y, 1)))
            self.assertTrue(divides((g[0], -g[1]), (y, 1)))
            self.assertEqual((x + y) % p, 0)
            self.assertNotEqual((x - y) % p, 0)
        self.assertTrue(all(divides((2, 1), (x, 1)) for x in (2, 12)))

    def check_paths(self, factors, x, total, expected_amplitudes):
        endpoint = (x, 1)
        hits = scan(norm(endpoint))
        paths = Counter()
        amplitudes = Counter()
        for labels in permutations(range(len(factors))):
            word = [factors[j] for j in labels]
            z, path = prefixes(word)
            self.assertEqual(z, endpoint)
            paths[path] += 1
            trace, amplitude = transfer(word)
            self.assertEqual(trace, 1 + norm(z))
            # At zero shift the amplitude sums suffix norms in this order.
            self.assertEqual(amplitude, sum(prefixes(reversed(word))[1]))
            self.assertLess(trace, amplitude)
            self.assertLess(amplitude, total)
            amplitudes[amplitude] += 1

        self.assertEqual(amplitudes, expected_amplitudes)
        self.assertEqual(sorted(paths.values()), sorted(expected_amplitudes.values()))
        distinct = set().union(*paths)
        self.assertEqual(sorted(distinct), hits)
        self.assertEqual(sum(distinct), total)
        self.assertGreater(sum(sum(path)*count for path, count in paths.items()), total)

    def test_diamond(self):
        self.check_paths([(2, -1), (3, 2)], 8, 84, {79: 1, 71: 1})

    def test_cube(self):
        self.check_paths([(2, -1), (2, -1), (2, 3)], 18, 434,
                         {404: 2, 396: 2, 356: 2})

    def test_diamond_to_cube_gap(self):
        x, h = 8, 5
        start, end = (x, 1), (x + 2*h, 1)
        self.assertEqual(h*(x + h), norm(start))
        self.assertEqual(norm(end), 5*norm(start))
        self.assertFalse(divides(start, end))
        for point in (start, end):
            self.assertTrue(divides((2, -1), point))
        self.assertTrue(divides((3, 2), start))
        self.assertFalse(divides((3, 2), end))
        self.assertFalse(divides((3, -2), start))
        self.assertTrue(divides((3, -2), end))

    def test_unit_imaginary_column(self):
        for x in range(101):
            with self.subTest(x=x):
                divisors = gaussian_divisors((x, 1))
                self.assertEqual(sorted(map(norm, divisors)), scan(x*x + 1))
                for a, b in product(divisors, repeat=2):
                    self.assertEqual(divides(a, b), norm(b) % norm(a) == 0, (a, b))

    def test_pair_from_counts(self):
        for x in range(1, 151):
            z = (x, 1)
            b = norm(z)
            lifts = {norm(g): g for g in gaussian_divisors(z)}
            self.assertEqual(sorted(lifts), scan(b))
            for p, q in product(lifts, repeat=2):
                gh = multiply(lifts[p], lifts[q])
                self.assertEqual(divides(gh, z), b % (p*q) == 0, (x, p, q))
            if len(lifts) > 2:
                p = sorted(lifts)[1]
                self.assertLessEqual(p, x)
                self.assertEqual(scan(p), [1, p])
                h = quotient(z, lifts[p])
                self.assertGreater(norm(h), 1)
                self.assertEqual(norm(h)*p, b)
                self.assertEqual(multiply(lifts[p], h), z)
                self.assertGreater(norm(h), x // p)
        # The same two individual edges can exist without their product.
        g = (2, -1)
        self.assertTrue(divides(g, (8, 1)))
        self.assertFalse(divides(multiply(g, g), (8, 1)))
        self.assertTrue(divides(multiply(g, g), (18, 1)))
        self.assertTrue(divides(multiply(g, g), (43, 1)))
        self.assertTrue(divides(g, (38, 1)))
        self.assertFalse(divides(multiply(g, g), (38, 1)))
        # Norms alone do not fix the orientation of a specified edge.
        self.assertEqual(5 * 13, norm((8, 1)))
        self.assertFalse(divides(multiply((2, 1), (3, 2)), (8, 1)))
        self.assertEqual(multiply(g, (3, 2)), (8, 1))

    def test_real_five(self):
        divisors = gaussian_divisors((5, 0))
        self.assertEqual(sorted(map(norm, divisors)), [1, 5, 5, 25])
        self.assertIn((2, 1), divisors)
        self.assertIn((1, 2), divisors)
        self.assertFalse(divides((2, 1), (1, 2)))

    def test_exact_recurrence(self):
        for x in range(1, 81):
            z = (x, 1)
            factors = gaussian_divisors(z)
            free = True
            for gap in range(1, x + 1):
                earlier = (x - gap, 1)
                for g in factors:
                    repeat = divides(g, earlier)
                    self.assertEqual(repeat, gap % norm(g) == 0, (x, gap, g))
                    if norm(g) > 1 and repeat:
                        free = False
                self.assertEqual(free, all(norm(z) % d for d in range(2, gap + 1)))
            self.assertEqual(free, len(scan(norm(z))) == 2)

    def test_boundary_returns(self):
        for x, g, cofactor in ((8, (2, -1), (1, 1)), (18, (2, 3), (1, -1))):
            p = norm(g)
            y = x - p
            self.assertTrue(divides(g, (x, 1)))
            self.assertEqual(multiply(g, cofactor), (y, 1))
            self.assertEqual(norm((y, 1)), 2*p)
        # An odd input can return to norm p itself.
        self.assertTrue(divides((2, 1), (7, 1)))
        self.assertEqual(7 - norm((2, 1)), 2)

    def test_adjoint_step(self):
        g = (2, -1)
        self.assertEqual(quotient((8, 1), g), (3, 2))
        self.assertEqual(quotient((13, 1), g), (5, 3))
        self.assertEqual(quotient((18, 1), g), (7, 4))
        self.assertEqual(multiply(g, (2, 3)), (7, 4))
        for x in range(1, 121):
            z = (x, 1)
            for g in gaussian_divisors(z):
                b = quotient(z, g)
                partners = gaussian_divisors(b)
                for k in range(x // norm(g) + 1):
                    v = (x - k*norm(g), 1)
                    a = quotient(v, g)
                    self.assertEqual(b, (a[0] + k*g[0], a[1] - k*g[1]))
                    for h in partners:
                        self.assertEqual(divides(h, a), k % norm(h) == 0, (z, g, h, k))

    def test_repeated_edges(self):
        g = (2, -1)
        for h, x in (((3, 2), 73), (g, 43), (multiply(g, g), 193)):
            gh = multiply(g, h)
            returns = [k for k in range(1, x // norm(g) + 1)
                       if divides(gh, (x - k*norm(g), 1))]
            self.assertTrue(divides(gh, (x, 1)))
            self.assertEqual(returns, [norm(h)])
        # The second factor must already be present at the chosen endpoint.
        self.assertTrue(divides(g, (23, 1)))
        self.assertFalse(divides(multiply(g, g), (23, 1)))
        self.assertTrue(divides(multiply(g, g), (23 - norm(g), 1)))

    def test_orientation(self):
        self.assertEqual(norm((3, 1)), 10)
        self.assertEqual(norm((2, 1)), 5)
        self.assertTrue(divides((2, -1), (3, 1)))
        self.assertFalse(divides((2, 1), (3, 1)))
        self.assertFalse(divides((2, -1), (2, 1)))

    def test_first_repeat(self):
        z = (12, 1)
        self.assertEqual(norm(z), 145)
        factors = [g for g in gaussian_divisors(z) if norm(g) > 1]
        repeats = [gap for gap in range(1, 13)
                   if any(divides(g, (12 - gap, 1)) for g in factors)]
        self.assertEqual(repeats, [5, 10])
        self.assertTrue(divides((2, 1), (7, 1)))
        self.assertTrue(divides((2, 1), z))


    def test_lifted_product(self):
        for h in range(1, 12):
            start = (2*h, 1)
            for r in gaussian_divisors(start):
                p, v = norm(r), norm(start)//norm(r)
                square = multiply(r, r)
                for y in range(2*p):
                    lifted = ((p*y+2)*h, 1)
                    self.assertTrue(divides(r, lifted))
                    self.assertEqual(divides(square, lifted), (y-v) % p == 0)
        # The other face has the same norm and misses the original point.
        self.assertTrue(divides((3, 2), (8, 1)))
        self.assertFalse(divides((3, -2), (8, 1)))
        self.assertTrue(divides(multiply((3, 2), (3, 2)), (268, 1)))
        self.assertFalse(divides(multiply((3, -2), (3, -2)), (268, 1)))

    def test_lifted_face_and_exact_factor(self):
        for h in range(40):
            point = (2*h, 1)
            b = norm(point)
            target = ((b+2)*h, 1)
            self.assertEqual(quotient(target, multiply(point, point)), (h, -1))
            self.assertNotEqual(multiply(multiply(point, point), (h, 1)), target)
            for t in (0, 1, b-1, b, b+1, b*b+b):
                z = ((t+2)*h, 1)
                self.assertEqual(norm(z)-t*t*norm((h, 1)), (1+t)*(b-t))
                self.assertEqual(norm(z) == t*t*norm((h, 1)), t == b)
        # The later root passes square division but misses the specified cofactor.
        self.assertEqual(norm((915, 1)) % 13**2, 0)
        self.assertNotEqual(norm((915, 1)), 13**2*norm((61, -1)))


    def test_large_repeated_prime_cube(self):
        # h = 2k with k a multiple of all counts through m+1.
        for m, k in ((0, 1), (1, 2), (3, 12), (4, 60)):
            h = 2*k
            x = (4*h*h+3)*h
            self.assertTrue(all(k % d == 0 for d in range(1, m+2)))
            self.assertGreater(x, m)
            self.assertEqual(x % 2, 0)
            self.assertTrue(all((x*x+1) % d for d in range(2, m+1)))
            def prime_step(z):
                candidates = [g for g in gaussian_divisors(z) if norm(g) > 1]
                g = min(candidates, key=norm)
                self.assertEqual(scan(norm(g)), [1, norm(g)])
                return g
            g = prime_step((2*h, 1))
            j = prime_step((h, -1))
            self.assertNotEqual(norm(g), norm(j))
            self.assertGreater(min(norm(g), norm(j)), m)
            cube = {prefixes(order) for order in permutations((g, g, j))}
            self.assertEqual(len(cube), 3)
            self.assertEqual(len({u for u, _ in cube}), 1)
            for u, chain in cube:
                self.assertTrue(divides(u, (x, 1)))
                self.assertEqual(chain[-1], norm(g)**2*norm(j))
        # A single copy of each step is insufficient.
        self.assertTrue(divides(multiply((2, -1), (3, 2)), (8, 1)))
        self.assertFalse(divides(multiply((2, -1), (2, -1)), (8, 1)))


if __name__ == "__main__":
    unittest.main()
