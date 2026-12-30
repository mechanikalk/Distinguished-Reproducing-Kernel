"""Check boundary cases and the actual inputs of the observables."""
from fractions import Fraction as F
import gzip
import json
import unittest

import check_thermal as audit


class ExactChecks(unittest.TestCase):
    def test_cold_power_and_reached_contacts(self):
        for r in [F(0), F(1, 640), F(1, 64), F(1, 8), F(1), F(4), F(13, 5)]:
            h, q = 1+r, r/(1+r)
            for k in [0, 1, 2, 5, 31, 65, 641]:
                H = h**k
                self.assertLessEqual(k*q, H-1)
                self.assertLessEqual(1-1/H, k*r)
                if H > 2:
                    self.assertGreater((2*k+1)*q, 1)
                if k*q > 1:
                    self.assertGreater(H**3, 2)
                if h**(3*k) > 2:
                    self.assertGreater((6*k+1)*q, 1)
            m = 0
            for n in range(1, 5):
                m = (1+m)**6
                self.assertGreaterEqual(m, n)
                self.assertEqual((1+m)*q > 1, r > F(1, m))
                self.assertEqual((1+m)*q == 1, r == F(1, m))
                if (1+m)*q >= 1:
                    self.assertGreater((2*(1+m))*q, 1)
                    self.assertGreater((1+(1+m)**6)*q, 1)

    def test_contact_pattern_outside_labels(self):
        def contact(x, y):
            return sum(a*b for a, b in zip(x, y)) == 1
        e, f, j = (1, 0), (0, 1), (1, 1)
        self.assertTrue(contact(e, e) and contact(j, e) and contact(j, f))
        self.assertFalse(contact(e, f))
        labels = [(F(i, 2), 0) for i in range(-5, 6)]
        for x in labels:
            for y in labels:
                for t in [*labels, e, f, j]:
                    if contact(x, t) and contact(y, t):
                        self.assertEqual(x, y)

    def test_blank_quadrance_and_cutoff(self):
        d = 1
        prior = None
        for _ in range(4):
            m = d*d
            a = 2*(1+m)
            T, S = F(m, a), F(1, a)
            u = F(1, d)
            p = u*u
            t = p/(1+p)
            self.assertEqual(t, 2*S)
            self.assertEqual(1-t, 2*T)
            self.assertEqual(S == T, d == 1)
            if prior is not None:
                self.assertLess(t, prior)
                self.assertGreater(prior/(1-prior), p)
            prior = t
            for b in (F(0), u/2, u, F(3, 5)):
                points = {(u, b), (u, -b)}
                self.assertEqual(len(points), 1 if b == 0 else 2)
                for x, y in points:
                    self.assertEqual(1-d*x, 0)
                    radius = x*x+y*y
                    reading = radius/(1+radius)
                    self.assertEqual(reading == t, b == 0)
                    self.assertEqual(reading > t, b != 0)
            for c, k in [(a+1, 1), (a, 1), (a-1, 1), (3*a, 3), (8*a, 3), (5, 2)]:
                Y = F(k, c)
                q = 2*Y
                radius = q/(1-q)
                total = F(c*m+a*k, a*c)
                self.assertEqual(total, T+Y)
                self.assertEqual(radius < p, 2*total < 1)
                self.assertEqual(radius == p, 2*total == 1)
                self.assertEqual(radius > p, 2*total > 1)
                self.assertEqual(1-q == t, Y == T)
            d = (1+m)**3

    def test_nearest_contacts_where_the_peak_is_unique(self):
        # A two-coordinate rational slice of the contact plane.
        # All z with y.z=1 have the form y/|y|²+c*(-y₂,y₁).
        for d in (1, 8, 65**3):
            peak = (F(d), F(0))
            rows = [peak, (F(0), F(d, 2)), (F(d, 3), F(d, 4))]
            for x, y in rows:
                norm = x*x + y*y
                for c in (F(0), F(1, d*d), F(-1, d*d), F(2)):
                    u, v = x/norm-c*y, y/norm+c*x
                    self.assertEqual(x*u+y*v, 1)
                    self.assertEqual(u*u+v*v, 1/norm+c*c*norm)
                    t = u*u+v*v
                    self.assertGreaterEqual(t, F(1, d*d))
                    self.assertEqual(t == F(1, d*d), (x, y) == peak and c == 0)
                    self.assertEqual(t == F(1, d*d), (u, v) == (F(1, d), 0))
                    self.assertEqual((1+x*u+y*v)**3, 8)
                    self.assertEqual(1-x*u-y*v, 0)
                    self.assertFalse(norm < 1 and t < 1)

    def test_complementary_cooling(self):
        previous = None
        for m in (1, 64, 65**6, (1+65**6)**6):
            outer = F(m, 2*(1+m))
            inner = F(1, 2*(1+m))
            self.assertEqual(outer+inner, F(1, 2))
            self.assertEqual(outer == inner, m == 1)
            p, q = 2*inner/(1-2*inner), 4*inner/(3-4*inner)
            self.assertEqual(m*p, 1)
            self.assertLess(q, p)
            total, excess = p+q, (1+p)*(1+q)-1
            joint = 2*total+excess
            self.assertEqual(m*joint, 5)
            for gain in (F(1, 10), F(1), F(m, 5), F(m), F(11)):
                self.assertEqual(gain*joint < 1, 5*gain < m)
                self.assertEqual(gain*joint == 1, 5*gain == m)
                self.assertEqual(gain*joint > 1, 5*gain > m)
                self.assertTrue(0 < gain*total < gain*excess < gain*joint)
            energy = inner*total
            raw = inner*(2+total)
            if previous:
                t, s, old, unshifted = previous
                self.assertTrue(outer > t and s > inner > 0)
                self.assertEqual(outer-t, s-inner)
                self.assertTrue(0 < energy < old and 0 < raw < unshifted)
                self.assertEqual(unshifted-raw, old-energy+2*(outer-t))
            previous = outer, inner, energy, raw

    def test_joint_suppression_is_finite(self):
        for m in (1, 64, 125):
            for radius in (1, 64, 65**6):
                d = (1+radius)**3
                curvature = radius*(1+radius)**2
                quadrance = F(radius, 1+radius)
                point = F(1, d**(m+1))
                response = curvature*point
                self.assertEqual(d**m*response, quadrance)
                self.assertTrue(0 < m*point < 1)
                self.assertTrue(0 < m*response < quadrance < 1)
                self.assertEqual(d**(m+1)*point, 1)

    def test_product_of_complementary_modes(self):
        # Exact coordinate check, independent of the Lean proof ledger.
        def readings(m):
            t, s = F(m, 2*(1+m)), F(1, 2*(1+m))
            x, y = 1/(1-2*t), 1/(1-2*s)
            w, u = 1/(1-F(4, 3)*t), 1/(1-F(4, 3)*s)
            first, second = x*y, w*u
            a, n = (x+w-2)+(y+u-2), (x*w)*(y*u)
            raw, norm = t*(x+w)+s*(y+u), t*(x+w-2)+s*(y+u-2)
            self.assertEqual(first, F((m+1)**2, m))
            self.assertEqual((3*first+4)*second, 9*first)
            self.assertEqual(a+4, first+F(4, 3)*second)
            self.assertEqual(n, first*second)
            self.assertEqual(raw, first/2+second-F(5, 2))
            self.assertEqual(raw-norm, 1)
            return first, second, a, n, raw, norm

        for m, n in ((1, 64), (64, 65**6), (3, 4), (64, 65), (10**10, 10**10+1)):
            f, g, a, b, u, v = readings(m)
            ff, gg, aa, bb, uu, vv = readings(n)
            self.assertEqual(m*n*(ff-f), (n-m)*(m*n-1))
            self.assertEqual((3*f+4)*(3*ff+4)*(gg-g), 36*(ff-f))
            self.assertTrue(ff > f and gg > g and aa > a and bb > b)
            self.assertEqual(uu-u, vv-v)
            self.assertGreater(uu, u)

    def test_total_cut_hot_report(self):
        # For (a,b)=(2,3), H is the original kernel diagonal.
        def report(H):
            return H**2, H, (H**2-1)/2, H-1

        for H in [F(1), F(10001, 10000), F(8), F(65**3)]:
            R, S, I, F0 = report(H)
            A = I-F0
            raw = (2*H+1)*(H-1)**2/6
            self.assertEqual(2*A, F0**2)
            self.assertEqual(3*raw, (2*H+1)*A)
            if H > 1:
                self.assertLess(raw/H, A)
                self.assertLess(A, raw)
            for k in [F(1), F(5, 4), F(8)]:
                r, s, i, g = report(k)
                P, Q, J, f = report(H*k)
                self.assertEqual((P, Q), (R*r, S*s))
                self.assertEqual((J, f), (I+R*i, F0+S*g))
                self.assertEqual(J-f-A, R*(i-g)+(R-S)*g)
                self.assertEqual(J-f-A, S*(i-g)+(R-S)*i)
        small = F(17, 16)
        delta = (small-1)**2/2
        for x in [F(1), F(8), F(65**3)]:
            H = (1+x*x)**3
            successor = (1+H*H)**3
            self.assertLess(H*small, successor)
            self.assertLess((H-1)**2/2 + delta, (H*small-1)**2/2)
            self.assertLess((H*small-1)**2/2, (successor-1)**2/2)

    def test_total_cut_power_and_gap(self):
        # The comparison between the raw step and its square
        # is strict even when the first multiplier equals one.
        for a, b in [(2, 1), (1, 1), (4, 3), (2, 3), (6, 3)]:
            t = F(1001, 1000)
            H, v = t**(2*b), t**(-3*a)
            U = (H-1)**2*(2*H+1)/6
            D = (H*H-1)**2*(2*H*H+1)/6
            R = v*H**3
            self.assertEqual(R*t**(-3*(a+2*b)), v*v)
            self.assertLess(R, 2*v*v)
            self.assertLess((1+R)*U, v*v*D)
            self.assertEqual(R == 1, a == 2*b)
            for h in [F(2), F(13, 2), F(65)]:
                H = h**b
                self.assertLess(H**3, 12*(H-1)**2*(2*H+1)/6)
                self.assertEqual(H**6 / (h**3)**a, (h**3)**(2*b-a))

    def test_radial_density_and_finite_intervals(self):
        def weight(h):
            return (h-1)**2 * (2*h+1) / 6

        def quadrance(h):
            return 1 - 1/h

        def slope(h, H):
            return (weight(H)-weight(h)) / (quadrance(H)-quadrance(h))

        for h in [F(1), F(7, 6), F(2), F(491, 7)]:
            j = h**2 * (h-1)
            R = h*j
            self.assertEqual(R, quadrance(h)*h**4)
            self.assertEqual(R, h**2*(h**2-h))
            for k in [F(10001, 10000), F(7, 6), F(2), F(17)]:
                H = h*k
                v = quadrance(H)-quadrance(h)
                self.assertEqual((h*v, H*v), (quadrance(k), k-1))
                self.assertEqual(weight(H)-weight(h), h**3*weight(k) + j*(k*k-1)/2)
                self.assertLess(R, slope(h, H))
                self.assertLess(slope(h, H), H**4-H**3)
                self.assertLess(slope(h, H), H**4-h**3)
                if h**4 >= H**3:
                    self.assertLess(h**4-H**3, slope(h, H))
        # At h=2 the curvature alone equals the secant from 3/2.
        # The nearer lower shell rejects it.
        self.assertEqual(slope(F(3, 2), F(2)), 4)
        self.assertEqual(slope(F(7, 4), F(2)), F(553, 96))
        self.assertLess(4, F(553, 96))
        self.assertLess(F(553, 96), 8)
        self.assertEqual(slope(F(2), F(3)), 23)

    def test_mass_and_entropy_products(self):
        def readings(m):
            p, q, j = F(1, m), F(2*m, m+3), F(2, 3*m+1)
            f, g = (1+m)*(1+p), (1+q)*(1+j)
            outer, contact = m*q/6, p*j/6
            z, n = outer*contact, f*g
            self.assertEqual(36*z, q*j)
            self.assertEqual(g+108*z, 3)
            self.assertEqual(9*(3*f+4)*z, 1)
            self.assertEqual(n, (9*f)**2*z)
            self.assertTrue(0 < z < 1)
            self.assertEqual(m*(m*(3*f+4))*n, 9*(1+m)**4)
            if n.denominator == 1:
                self.assertEqual(9 % m, 0)
            return f, g, m+p+q+j, n, z

        self.assertEqual(readings(1), (4, F(9, 4), 3, 9, F(1, 144)))
        self.assertEqual(readings(64)[4], F(64, 9*12931))
        for m in [*range(1, 100), 65**6, 10**40]:
            f, g, a, w, z = readings(m)
            for n in (m+1, (m+1)**6):
                ff, gg, aa, ww, zz = readings(n)
                self.assertTrue(gg > g and ww > w and zz < z)
                self.assertNotEqual(ww.denominator, 1)
                ratio = z/zz
                self.assertEqual((3*f+4)*(ratio-1), 3*(ff-f))
                self.assertTrue(0 < 1-1/ratio < ratio-1 < ff-f < aa-a)

    def test_joint_total_on_one_actual_output(self):
        # The same x enters both measurements. a=2(1+m) is even,
        # so no square root is needed in the amplitude power.
        def loss(h, m, b):
            y = F(b, 3*(1+m-b))
            lower = F(b, 3*(1+m)-2*b)
            r = F(1, h**(3*(1+m-b)))
            s = r/h**b
            value = (1-r)*y - (1-s)*lower
            total = y-lower
            self.assertEqual(total, y*lower)
            self.assertTrue(0 < value < total)
            return value, total

        for m in (1, 2, 3, 7, 64):
            previous = 0
            for origin in (0, 1, 2, 5, 100):
                x = (1+origin**2)**3
                h = 1+x*x
                a, u = loss(h, m, m)
                b, v = loss(h, m, 1)
                self.assertEqual(u*v-a*b, a*(v-b)+(u-a)*v)
                self.assertLess(previous, a*b)
                self.assertLess(a*b, u*v)
                previous = a*b
            self.assertLess(u*v-previous, F(1, 10**36))

    def test_joint_direct_interval(self):
        def read(m):
            radii = m, F(1, m), F(2*m, m+3), F(2, 3*m+1)
            quad = [F(r, 1+r) for r in radii]
            t, s = quad[0]/2, quad[1]/2
            a = sum(radii)
            weight = F(1)
            for r in radii:
                weight *= 1+r
            norm = t*(radii[0]+radii[2]) + s*(radii[1]+radii[3])
            raw = norm+2*(t+s)
            self.assertEqual(4*raw, 2*a+sum(radii[2:]))
            self.assertEqual(sum(quad), F(5, 3))
            self.assertEqual(t+s, F(1, 2))
            return a, weight, norm, raw, a+sum(quad), 2*a

        self.assertEqual(read(1), (3, 9, F(3, 4), F(7, 4), F(14, 3), 6))
        for m in (1, 64, 65**6):
            d = (1+m)**3
            *_, hi = read(m)
            for n in (d*d, (1+d*d)**6):
                a, _, _, _, lo, _ = read(n)
                self.assertTrue(hi < d < n < a < lo)
        # Ordered counts alone do not separate these particular intervals.
        self.assertGreater(read(64)[-1], read(65)[-2])

    def test_reciprocity_and_complementarity(self):
        for t in (F(1, 130), F(1, 4), F(1, 3), F(32, 65)):
            for s in (F(1, 130), F(1, 4), F(1, 6), F(32, 65)):
                m, p = 1/(1-2*t)-1, 1/(1-2*s)-1
                self.assertEqual(m*p == 1, 2*t+2*s == 1)
                q, j = 1/(1-F(4, 3)*t)-1, 1/(1-F(4, 3)*s)-1
                norm = t*(m+q)+s*(p+j)
                raw = t*(m+q+2)+s*(p+j+2)
                self.assertEqual(raw-norm == 1, m*p == 1)

    def test_peak_mode_threshold(self):
        # A mode at twice the ratio as quadrance has spread 1-2T.
        # A zero or negative spread cannot be an inverse form diagonal.
        def radii(t):
            spreads = 1-2*t, 1-F(4, 3)*t
            if min(spreads) <= 0:
                return None
            return tuple(1/u-1 for u in spreads)

        m = 0
        for n in range(1, 5):
            m = (1+m)**6
            high = F(m, 2*(1+m))
            p, q = radii(high)
            self.assertEqual((p, q), (m, F(2*m, 3+m)))
            self.assertLess(q, p)
            self.assertEqual((1+m)*(1-2*high), 1)
            self.assertLess(n*(1-2*high), 1)
            for b in range(1, n+3):
                t = F(b, n)
                pair = radii(t)
                self.assertEqual(pair is not None and max(pair) <= m, t < high)
                self.assertEqual(t < high, 2*b < n)
            for c in [F(1, 8), F(1, 2), F(1), F(3, 2), F(10)]:
                a = c*m
                t = a/(2*(1+a))
                self.assertEqual(max(radii(t)) <= m, t <= high)
                self.assertEqual(max(radii(t)) == m, t == high)
            if n <= 2:
                self.assertEqual(high, [F(1, 4), F(32, 65)][n-1])

    def test_peak_energy_and_entropy(self):
        m = 1
        for _ in range(3):
            n = (1+m)**6
            s, t = F(m, 2*(1+m)), F(n, 2*(1+n))
            i, j, p, q = m, F(2*m, m+3), n, F(2*n, n+3)
            b, a = i+j, p+q
            g = t*a-s*b
            self.assertLess(s, t)
            self.assertGreater(g, 0)
            self.assertEqual(t*(a+2)-s*(b+2), g+2*(t-s))
            # Direct product subdivisions of the two entropy readings.
            self.assertLess(2*b, a+F(p, 1+p)+q/(1+q))
            x, y = F(1+p, 1+i), (1+q)/(1+j)
            self.assertEqual(t*(a-b)+s*(2-1/x-1/y), g)
            self.assertEqual(s*(a-b)+t*(x+y-2), g)
            m = n

    def test_weighted_shell_order(self):
        for a, b in [(4, 1), (6, 2), (8, 1), (12, 5)]:
            k, l = 3*a-6*b, 3*a-4*b
            y, z = F(2*b, k), F(2*b, l)

            def read(h):
                r, s = h**(-k//2), h**(-l//2)
                f = (1-s)*z
                return r, s, (1-r)*y-f, f

            for h in [F(1), F(23, 21), F(2), F(65)]:
                for v in [F(1001, 1000), F(2), F(7, 2)]:
                    r, s, i, j = read(h)
                    _, _, x, w = read(v)
                    _, _, p, q = read(h*v)
                    self.assertEqual((p-i, q-j), (r*x+(r-s)*w, s*w))
                    self.assertGreater(p, i)
                    self.assertGreater(q, j)

    def test_both_tables_peak_at_the_same_row(self):
        # Each compact point x has 1 + r = h*h. Then x/h is a
        # rational representative of its matched partner shell.
        def dot(x, y):
            return sum(a*b for a, b in zip(x, y))

        for lengths in [[(0, 1)], [(3, 4)], [(0, 1), (3, 4), (4, 3), (12, 5)]]:
            compact, partner = set(), set()
            for a, b in lengths:
                c = {0: 1, 3: 5, 4: 5, 12: 13}[a]
                self.assertEqual(a*a + b*b, c*c)
                for sign in (-1, 1):
                    pair = (F(sign*a, b), F(0))
                    for x in (pair, pair[::-1]):
                        u = tuple(t*F(b, c) for t in x)
                        compact.add(x)
                        partner.add(u)
                        self.assertEqual(1 + dot(x, x), 1/(1 - dot(u, u)))
            r = max(dot(x, x) for x in compact)
            d = (1+r)**3
            for rows, read in [(compact, lambda z: (1+z)**3),
                               (partner, lambda z: 1/(1-z)**3)]:
                outputs = set()
                for x in rows:
                    for y in rows:
                        label = read(dot(x, y))
                        outputs.add(label)
                        self.assertEqual(label**2 == d*d, x == y and read(dot(x, x)) == d)
                self.assertEqual({a for a in outputs if a*a >= d*d}, {d})

    def test_retaining_the_first_outputs(self):
        # Full compact cells from the blank, keeping earlier points.
        rows = {0}
        for top in (1, 8, 65**3, (1 + 65**6)**3):
            old = rows
            r = max(x*x for x in old)
            rows = old | {(1+x*y)**3 for x in old for y in old}
            self.assertTrue(old < rows)
            self.assertEqual(top*top, (1+r)**6)
            self.assertEqual({a for a in rows if a*a >= (1+r)**6}, {top})
            self.assertGreaterEqual(top*top, r+1)

    def test_exceptional_pair_at_positive_scales(self):
        # Represent a + b*z by (a, b), with z^2 = -3.
        def multiply(u, v):
            a, b = u
            c, d = v
            return a*c-3*b*d, a*d+b*c

        def cube(t):
            u = (1, t)
            return multiply(multiply(u, u), u)

        self.assertEqual(cube(1), (-8, 0))
        self.assertEqual(multiply(cube(-1), (F(-1, 8), 0)), (1, 0))
        self.assertEqual((cube(2), cube(-2)), ((-35, -18), (-35, 18)))
        for t in [F(1, 2), F(99, 100), F(1), F(101, 100), F(2), F(8)]:
            a, b = cube(t)
            c, d = cube(-t)
            self.assertEqual((a-c, b-d), (0, 6*t*(1-t*t)))
            self.assertEqual(cube(t) == cube(-t), t == 1)

    def test_feedback_contact_and_reversal(self):
        # Work in Q[r] with r^2 = -3. Feedback pairs the first reading
        # with the adjoint of the second, including the blank at a pole.
        def multiply(u, v):
            a, b = u
            c, d = v
            return a*c-3*b*d, a*d+b*c

        def adjoint(u):
            return u[0], -u[1]

        def cube(u):
            return multiply(multiply(u, u), u)

        def cell(z):
            a, b = z
            c, d = cube((1-a, -b))
            norm = c*c+3*d*d
            return cube((1+a, b)), (c/norm, -d/norm) if norm else (0, 0)

        def feedback(readings):
            k, l = readings
            return cell(multiply(k, adjoint(l)))

        blank = ((8, 0), (0, 0))
        unit = ((1, 0), (1, 0))
        exceptional = ((-8, 0), (F(-1, 8), 0))
        self.assertEqual(feedback(exceptional), blank)
        self.assertEqual(feedback(blank), unit)
        self.assertEqual(feedback(unit), blank)
        for i in range(-4, 5):
            for j in range(-4, 5):
                z = F(i, 2), F(j, 2)
                readings = cell(z)
                contact = feedback(readings)[1] == (0, 0)
                reverse = readings == cell(adjoint(z))
                self.assertEqual(contact, i == 0)
                self.assertEqual(contact and reverse, i == 0 and j in (-2, 0, 2))
                self.assertEqual(multiply(*readings) == (1, 0), contact and reverse)
                self.assertEqual(readings == unit, z == (0, 0))
                self.assertEqual(readings == exceptional, i == 0 and abs(j) == 2)
                if contact:
                    self.assertEqual(feedback(readings), blank)

    def test_curvature_and_squared_test(self):
        # Choose h with rational square root so no root approximations enter.
        for root in [F(1), F(5, 4), F(3, 2), F(3), F(19)]:
            h = root ** 2
            t = 1 / h
            q = 1 - t
            d = h ** 3
            amp = 1 / root ** 3
            self.assertEqual(d * amp ** 2, 1)
            radial, transverse = q / (t * t), 1 / t
            j = radial * transverse
            self.assertEqual(radial, h ** 2 - h)
            self.assertEqual(j, d - h ** 2)
            self.assertEqual(j * amp ** 2, q)
            for a, b in [(1, 1), (2, 1), (3, 1), (4, 2), (11, 5)]:
                for gain in [F(1, 5), F(2), F(7, 3)]:
                    term = (gain * j) ** b * amp ** a
                    self.assertEqual(term ** 2, (gain * j) ** (b + b) / d ** a)
                    if a > b + b and d > 1 + gain ** (b + b):
                        self.assertLess(term, 1)
                    if a <= b + b and h >= 2 and gain == 2:
                        self.assertGreaterEqual(term, 1)

    def test_two_exact_readings(self):
        for root in [F(1), F(1001, 1000), F(3, 2), F(3)]:
            h = root**2
            p, m, q = 1/root**3, 1/h**3, 1 - 1/h
            j = (h**2 - h)*h
            self.assertEqual(p*p, m)
            self.assertEqual(m*j, q)
            for b in [1, 2, 4]:
                for a in [2*b-1, 2*b, 2*b+1]:
                    left, right = j**b * p**a, q**b
                    if root == 1:
                        self.assertEqual((left, right), (0, 0))
                        continue
                    self.assertEqual(p**a == m**b, a == 2*b)
                    self.assertEqual(left == right, a == 2*b)
                    self.assertEqual(left < right, 2*b < a)
                    self.assertEqual(left > right, a < 2*b)

    def test_same_width_recursion_at_and_away_from_the_unit(self):
        for a, b in [(1, 1), (2, 1), (3, 1), (4, 3), (9, 4)]:
            n, i, j, m = 2*b, 3*a, 4*b, 6*b
            for u in [F(1), F(17, 19), F(2, 3)]:
                def width(count):
                    return sum((u**p for p in range(count)), F(0))
                r, s, q = u**(i-m), u**(i-j), 1-u**n
                self.assertEqual((1-u)*width(n), q)
                self.assertEqual((1-u)*(width(i)-width(m)), (1-r)*u**m)
                self.assertEqual((1-u)*(width(i)-width(j)), (1-s)*u**j)
                self.assertEqual(r-s, r*q)
                if u == 1:
                    self.assertEqual((width(n), width(i)-width(m), width(i)-width(j)),
                                     (2*b, 3*a-6*b, 3*a-4*b))

    def test_unweighted_shell_and_cut(self):
        def mass(h):
            return (h-1)**2 * (2*h+1)/6, (h-1)*(h+1)/2

        def transported(h, end):
            a, f = mass(end/h)
            return h**3*a + h**2*(h-1)*f

        self.assertEqual(mass(F(1)), (0, 0))
        self.assertEqual(mass(F(2)), (F(5, 6), F(3, 2)))
        self.assertEqual(transported(F(2), F(4)), F(38, 3))
        for h in [F(1), F(5, 4), F(2), F(19, 6)]:
            a, f = mass(h)
            self.assertEqual(2*f+1, h**2)
            self.assertEqual(f+3*a, h**2*(h-1))
            self.assertEqual(a > 0, h > 1)
            self.assertEqual(f > 0, h > 1)
            self.assertEqual(transported(h, h), 0)
            for factor in [F(1001, 1000), F(2), F(7, 3)]:
                mid, end = h*factor, h*factor*F(11, 9)
                left, right = transported(h, mid), transported(mid, end)
                self.assertGreater(left, 0)
                self.assertGreater(right, 0)
                self.assertEqual(left + right, transported(h, end))
                self.assertEqual(a + left + right, mass(end)[0])

    def test_amplitude_repetition(self):
        for b in range(1, 17):
            for a in range(2*b + 1, 7*b + 1):
                def total(i):
                    return F(4*b*b, (3*i-6*b)*(3*i-4*b))

                z = total(a)
                first = z/total(2*a) - 1
                second = z/total(3*a) - 1
                product = (second-2*first)/2
                linear = first-product
                self.assertEqual(linear, 2 + F(6*b, 3*a-6*b) + F(4*b, 3*a-4*b))
                self.assertEqual(product, F(9*a*a, 4*b*b)*z)
                self.assertEqual(product, linear-1+6*z)
                # Calibration and the first ratio already determine both coefficients.
                self.assertEqual((first + 1 - 6*z)/2, linear)
                self.assertEqual(second + 4, 3*(first + 1) + 6*z)
                for c in [0, 1, 2, 3, 5, 8, 37]:
                    shift = F(c, a)
                    self.assertEqual(z/total(a+c), 1 + linear*shift + product*shift**2)

    def test_signed_channel_secant(self):
        def measured(a, b):
            t = F(b, a)
            y, lower = F(2*b, 3*a-6*b), F(2*b, 3*a-4*b)
            x, w = 1+3*y, 1+2*lower
            u = t*(x+w)
            self.assertEqual(2*u, 3*(y+lower))
            self.assertEqual(4*t*t*x*w, 9*(y-lower))
            self.assertEqual(y-lower, y*lower)
            return t, u, x, w

        readings = [measured(a, b) for b in range(1, 9)
                    for a in (2*b+1, 3*b, 4*b, 7*b+3, 101*b)]
        for t, u, x, w in readings:
            for s, v, y, z in readings:
                self.assertEqual(v-u, (s-t)*(x*y + w*z))
                self.assertEqual(t == s, u == v)
                self.assertEqual(t < s, u < v)
        self.assertEqual(measured(3, 1)[1], F(8, 5))
        self.assertEqual(measured(4, 1)[1], F(7, 8))

    @staticmethod
    def mode_geometry(t):
        x = 1 / (1 - 2*t)
        w = 1 / (1 - F(4, 3)*t)
        p, q = x-1, w-1
        return x, w, p, q, p+q, p*q, x*w

    def test_two_quadrances_and_half_shift(self):
        for b in range(1, 7):
            for a in range(2*b+1, 8*b+1):
                t = F(b, a)
                x, w, p, q, total, mixed, n = self.mode_geometry(t)
                self.assertEqual(1-1/x, 2*t)
                self.assertEqual(3*(1-1/w), 2*(1-1/x))
                self.assertEqual(n, 1+total+mixed)
                self.assertEqual(n+2*w, 3*x)
                self.assertEqual((2*total+n-1), 5*p)
                for c in [0, 1, 2, 3, a//2, a, 2*a]:
                    v = F(c, a)
                    shifted = self.mode_geometry(F(b, a+c))
                    ratio = mixed / shifted[5]
                    trial = 1 + v*x + 3*v*v*x
                    self.assertEqual(ratio-trial, v*w*(1-2*v))
                    self.assertEqual(ratio == trial, c == 0 or 2*c == a)
                    if 2*c == a:
                        self.assertEqual(4*ratio-9, 2*total+n-1)

    def test_normalized_mode_change(self):
        ratios = [F(1, 6), F(1, 4), F(1, 3), F(7, 20), F(13, 27), F(100, 201)]
        for t in ratios:
            x, w, p, q, a, g, n = self.mode_geometry(t)
            for s in [F(0), *ratios]:
                y, z, i, j, b, _, r = self.mode_geometry(s)
                d = 1 - s/t
                self.assertEqual(x/y, 1+d*p)
                self.assertEqual(w/z, 1+d*q)
                self.assertEqual(n/r, 1+d*a+d*d*g)
                if s and s != t:
                    # Recover both coefficients by elimination from measured ratios.
                    trial = (d*(n-1)-(n/r-1))/(d*(1-d))
                    self.assertEqual((n-1-trial, trial), (a, g))
                slope = p*y + q*z
                self.assertEqual(a-b, d*slope)
                self.assertEqual(slope+b, x*y+w*z-2)
                self.assertEqual(t*a-s*b, (t-s)*(slope+b))
                self.assertGreater(slope+b, 0)
                self.assertEqual(t > s, a > b)
                self.assertEqual(t > s, n > r)
                if s == 0:
                    self.assertEqual((b, r), (0, 1))

    def test_cold_pair_on_both_sides_of_exact_cut(self):
        for b in [1, 2, 11]:
            for gain in [1, 3, 10, 200, 100001]:
                cut = 2*(1+5*gain)*b
                for a in [2*b+1, cut-1, cut, cut+1, 2*cut]:
                    _, _, p, _, total, _, n = self.mode_geometry(F(b, a))
                    i, j = gain*total, gain*(n-1)
                    h = 2*i+j
                    self.assertEqual(h, 5*gain*p)
                    self.assertTrue(0 < i < j < h)
                    self.assertEqual(h < 1, cut < a)
                    self.assertEqual(h == 1, cut == a)
                    self.assertEqual(h > 1, cut > a)
                    self.assertLess(n, 3*a)
                    if a >= cut:
                        self.assertTrue(0 < i+gain*(1-1/n) <= i+j < 1)

    def test_shell_refinement(self):
        # Choose bottom diagonals and square upward to keep exact rational inputs.
        # Only actual radii squared and quadrances enter these rational checks.
        def readings(h):
            return h-1, 1-1/h

        for h in [F(1), F(1001, 1000), F(9, 8), F(3, 2), F(11)]:
            for k in [F(1), F(3, 2), F(7, 3)]:
                r, q = readings(h)
                s, v = readings(k)
                product, dual = readings(h*k)
                self.assertEqual(product, r+s+r*s)
                self.assertEqual(dual+q*v, q+v)
            root = h
            for _ in range(7):
                r, q = readings(root)
                upper, lower = readings(root**2)
                gap = r-q
                self.assertEqual(gap, r*q)
                self.assertEqual(upper, 2*r+r*r)
                self.assertEqual(lower+q*q, 2*q)
                self.assertEqual(upper-lower, 4*gap+gap*gap)
                self.assertLessEqual(lower, 2*q)
                self.assertLessEqual(2*q, 2*r)
                self.assertLessEqual(2*r, upper)
                root *= root

    def test_endpoint_equations_and_affine_freedom(self):
        ratios = [F(1, 1001), F(1, 4), F(1, 3), F(5, 11), F(100, 201)]
        for t in ratios:
            x, w, _, _, a, _, n = self.mode_geometry(t)
            for s in [F(0), *ratios]:
                if s >= t:
                    continue
                y, z, _, _, b, _, r = self.mode_geometry(s)
                f1, f2 = x/y, w/z
                q, radius = 2-1/f1-1/f2, f1+f2-2
                h, d, g = t-s, a-b, t*a-s*b
                left, right = s*q, t*radius
                self.assertEqual(f1*f2, n/r)
                self.assertEqual((left, right), (h*b, h*a))
                self.assertEqual((t*d+left, s*d+right), (g, g))
                self.assertEqual((t*(d+q)-g, g-s*(d+radius)), (h*q, h*radius))
                self.assertTrue(0 < d+q < d+radius)
                for k in [F(-1), F(0), F(1, 2), F(1), F(5)]:
                    # Agreement survives a joint rescaling. Calibration does not.
                    for trial in [d, k*d, k*d+1]:
                        v, u = t*trial+k*left, s*trial+k*right
                        self.assertEqual(v == u, trial == k*d)
                        self.assertEqual(v == u == g, trial == d and k == 1)
                        if v == u:
                            self.assertEqual(v, k*g)
                if not s:
                    self.assertEqual((d, radius, g), (a, a, t*a))
                    continue
                self.assertGreater(q, h)
                self.assertGreaterEqual(t.denominator*s.denominator*h, 1)
                raw1, raw2 = (t/s)*f1, (t/s)*f2
                rawq, rawr = 2-1/raw1-1/raw2, raw1+raw2-2
                change = t*(a+2)-s*(b+2)
                self.assertEqual(change, g+2*h)
                self.assertEqual(raw1*raw2, (t/s)**2*n/r)
                self.assertEqual((t*rawq, s*rawr), (left+2*h, right+2*h))
                self.assertEqual((t*(d+rawq), s*(d+rawr)), (change, change))
                # Merging the modes first destroys the calibrated equations.
                self.assertNotEqual(t*d+s*(1-r/n), g)
                self.assertNotEqual(s*d+t*(n/r-1), g)

    def test_energy_example_and_coincident_ratios(self):
        t, s = F(1, 3), F(1, 4)
        x, w, _, _, a, _, n = self.mode_geometry(t)
        y, z, _, _, b, _, r = self.mode_geometry(s)
        self.assertEqual((a, n, b, r), (F(14, 5), F(27, 5), F(3, 2), 3))
        self.assertLess(b+r-1, a+1-1/n)
        g = t*a-s*b
        self.assertEqual((g, g+2*(t-s)), (F(67, 120), F(29, 40)))
        self.assertEqual((2-y/x-z/w, x/y+w/z-2), (F(1, 2), F(7, 10)))
        # At equal ratios both quotient readings vanish. The scale is then free.
        for k in [F(-3), F(0), F(1), F(17)]:
            self.assertEqual(k*(2-x/x-w/w), k*(x/x+w/w-2))
            self.assertEqual(k*(2-x/x-w/w), 0)

    def test_three_repeats_as_a_factor_count_probe(self):
        # The third difference also works for unrestricted positive coefficients.
        def differences(values):
            a, b, c = values
            return a-1, b-2*a+1, c-3*b+3*a-1

        from itertools import product
        for n in range(6):
            for factors in product([F(1), F(5, 4), F(7, 2)], repeat=n):
                values = [F(1)]*3
                for x in factors:
                    d, e, f = differences(values)
                    values = [v*(1+i*x) for i, v in enumerate(values, 1)]
                    self.assertEqual(differences(values),
                                     (d+x*(1+d), e+2*x*(e+d), f+3*x*(f+e)))
                self.assertEqual(tuple(v > 0 for v in differences(values)),
                                 (n >= 1, n >= 2, n >= 3))
        for a, b in [(3, 1), (4, 1), (7, 2), (501, 250)]:
            x, w, _, _, _, _, n = self.mode_geometry(F(b, a))
            values = [(1+i*x)*(1+i*w) for i in [1, 2, 3]]
            self.assertEqual(differences(values), (x+w+n, 2*n, 0))

    def test_two_repeat_collision_for_positive_coefficients(self):
        from math import prod

        def readings(factors):
            return tuple(prod(1+j*x for x in factors) for j in (1, 2, 3))

        x, w, *_ = self.mode_geometry(F(1, 4))
        pair = readings((x, w))
        triple = readings((F(7, 2), F(1, 4), F(1, 3)))
        self.assertEqual(pair, (F(15, 2), 20, F(77, 2)))
        self.assertEqual(triple[:2], pair[:2])
        self.assertEqual(triple[2]-pair[2], F(7, 4))

    def test_two_repeats_count_form_diagonals(self):
        from itertools import product

        for n in range(7):
            for factors in product([F(1), F(5, 4), F(7, 2)], repeat=n):
                a = b = F(1)
                f, g = b-2*a+1, 4*a-b-5
                for t in factors:
                    f, g = f+2*t*(b-a), g-2*t*(f-1)
                    a, b = a*(1+t), b*(1+2*t)
                    self.assertEqual((f, g), (b-2*a+1, 4*a-b-5))
                self.assertEqual(f > 0 and g > 0, n == 2)
                if n == 2:
                    x, y = factors
                    self.assertEqual(((4*a-b-3)/2, f/2), (x+y, x*y))
                if n == 3:
                    x, y, z = factors
                    self.assertEqual(-g, 2*(x*(y-1)+y*(x-1)+(z-1)*(2*x*y-1)))
                    self.assertEqual(g == 0, x == y == z == 1)

    def test_distinct_shell_cuts_overlap(self):
        def band(*factors):
            return sum(1-1/t for t in factors), sum(t-1 for t in factors)

        for x in [F(1), F(13, 12), F(3, 2), F(41, 3)]:
            for y in [F(1), F(5, 4), F(7, 3)]:
                for z in [F(1), F(101, 99), F(13, 10)]:
                    lo, hi = band(x, y, z)
                    for a, b in [(x*y, z), (x*z, y), (x, y*z), (x*y*z, F(1))]:
                        left, right = band(a, b)
                        self.assertTrue(left <= lo <= hi <= right)
                        self.assertEqual(a*b, x*y*z)
                    h = x*y*z
                    cuts = [band(t, h/t) for t in [F(1), (1+h)/2, x, y, z, h]]
                    self.assertLessEqual(max(l for l, _ in cuts), min(u for _, u in cuts))

    def test_exchange_independently_recovers_both_increments(self):
        for a, b in [(0, 1), (3, 1), (6, 2), (9, 4), (17, 8)]:
            n, k, l = 2*b, 3*a-6*b, 3*a-4*b
            for u in [F(1), F(99, 100), F(4, 5), F(1, 5)]:
                r, s = u**k, u**l
                h = u**(-n)
                raw_a = (h-1)**2*(2*h+1)/6
                raw_f = (h-1)*(h+1)/2
                transfer = u**(3*a)*(raw_f+3*raw_a)
                self.assertEqual(transfer, r-s)
                f = n*(1-s)/l
                upper = n*(f-transfer)/k
                self.assertEqual(upper + f, n*(1-r)/k)
                self.assertEqual(upper > 0, u != 1)
                self.assertEqual(f > 0, u != 1)
                if a == 0:
                    self.assertEqual((upper, f), (raw_a, raw_f))

    def test_forgetting_a_measured_cut(self):
        # Separate rational check of the two-interval entropy calculation.
        # h is a form diagonal and the count pair is (4,1).
        def raw(h):
            return (h-1)**2*(2*h+1)/6

        def loaded(h):
            return (1-h**-3)/3 - (1-h**-4)/4

        for left in (F(1), F(5, 4), F(2)):
            for ratio in (F(11, 10), F(2), F(7, 3)):
                mid = left*ratio
                for right in (mid*F(3, 2), mid*2, mid*F(17, 5)):
                    w, v = raw(mid)-raw(left), raw(right)-raw(mid)
                    a, b = loaded(mid)-loaded(left), loaded(right)-loaded(mid)
                    f = (a+b)/(w+v)
                    self.assertTrue(a/w > mid**-6 > b/v > 0)
                    self.assertTrue(a/w > f > b/v)
                    self.assertEqual(w*f+v*f, a+b)
                    # Averaging preserves an already constant density.
                    self.assertEqual((w*f+v*f)/(w+v), f)
                    x, y = a/(w*f), v*f/b
                    self.assertEqual(a*(1-1/x), b*(y-1))
                    alpha, beta = a/(a+b), b/(a+b)
                    self.assertEqual(alpha + beta, 1)
                    self.assertEqual(alpha/x + beta*y, 1)
                    for c in (F(1), (1+x)/2, (2+x)/3, (1+2*x)/3, x):
                        d = x/c
                        for g in (F(1), (1+y)/2, (2+y)/3, y):
                            h = y/g
                            gap = alpha*((1-1/c)+(1-1/d))-beta*((g-1)+(h-1))
                            self.assertEqual(gap, alpha*(1-1/c)*(1-1/d)+beta*(g-1)*(h-1))
                            self.assertEqual(gap > 0, 1 < c < x or 1 < g < y)
                            self.assertGreaterEqual(gap, 0)
                    for trial in (f/2, f, 2*f, mid**-6):
                        self.assertFalse(w*trial < w*f and v*f < v*trial)
                    if (left, mid, right) == (1, 2, 4):
                        self.assertEqual((w, v), (F(5, 6), F(38, 3)))
                        self.assertEqual((3072*a, 3072*b), (176, 67))
                        self.assertEqual(f, F(3, 512))
                        self.assertEqual((x, y), (F(176, 15), F(228, 67)))
                        self.assertEqual((a*(F(1, 2)+1-2/x)-b*(y-1))/(a+b), F(73, 243))

    def test_mixed_reciprocal_obstruction(self):
        for h in (F(1), F(7, 5), F(2), F(65)):
            for k in (h, h+F(1, 7), h+2, 1+h**6):
                t, s = 1/h, 1/k
                for u in (F(0), F(1, 7), F(1, 2), F(17, 18), F(1)):
                    v = 1-u
                    form = u*h+v*k
                    spread = u*t+v*s
                    self.assertEqual(form*spread-1, u*v*(k-h)*(t-s))
                    self.assertEqual(form*spread == 1, h == k or u in (0, 1))
                    if k > h:
                        self.assertEqual((spread-s)/(t-s), u)
                        self.assertEqual((form-h)/(k-h), v)
                        for shift in (-u, F(0), u/2, u):
                            self.assertEqual((u-shift)*h+(v+shift)*k-form, shift*(k-h))
                            self.assertEqual(spread-((u-shift)*t+(v+shift)*s), shift*(t-s))

    def test_passage_across_consecutive_blank_thresholds(self):
        forms = [F(2)]
        for _ in range(4):
            forms.append(1+forms[-1]**6)
        for h, k in zip(forms, forms[1:]):
            t, s = 1/h, 1/k
            self.assertEqual(2*(1/(2*h)), t)
            for q in (s/2, s, (2*s+t)/3, (s+t)/2, (s+2*t)/3, t, (1+t)/2):
                jump = h*q < 1 < k*q
                self.assertEqual(jump, s < q < t)
                u, v = (q-s)/(t-s), (t-q)/(t-s)
                self.assertEqual(u*t+v*s, q)
                self.assertEqual(u+v, 1)
                self.assertEqual(jump, u > 0 and v > 0)
                if jump:
                    self.assertTrue(all(d*q != 1 for d in forms))
                    self.assertEqual((q/(1-q))/(1+q/(1-q)), q)

    def test_first_contact_cut(self):
        h, k = F(2), F(65)
        def loaded(z):
            return (1-z**-3)/3-(1-z**-4)/4
        def raw(z):
            return (z-1)**2*(2*z+1)/6
        u, v = loaded(h)/loaded(k), raw(h)/raw(k)
        self.assertEqual(u, F(196356875, 285605888))
        self.assertEqual(v, F(5, 536576))
        self.assertGreater(u, v)
        old, new = u/h+(1-u)/k, v/h+(1-v)/k
        self.assertEqual(old, F(12941694901, 37128765440))
        self.assertTrue(1/k < new < old < 1/h)
        self.assertEqual(old-new, (u-v)*(1/h-1/k))
        self.assertEqual((h+k)*(1/h+1/k)/4-1, F(3969, 520))

    def test_weighted_increments_between_endpoints(self):
        # Compare the two raw readings to the same interval with the amplitude.
        for t in [F(1), F(100, 99), F(5, 4), F(2), F(7)]:
            def mean(m):
                return (t**m-1)/m

            for a, b in [(3, 1), (5, 2), (8, 2), (9, 4), (18, 3)]:
                n, j = 2*b, 3*a
                k, l = j-3*n, j-2*n
                raw = n*(mean(3*n)-mean(2*n))
                lower = n*mean(2*n)
                weighted = n*(mean(-k)-mean(-l))
                bottom = n*mean(-l)
                self.assertEqual(raw, (t**n-1)**2*(2*t**n+1)/6)
                self.assertEqual(weighted, n*(bottom-t**(-k)+t**(-l))/k)
                curved = mean(j)-mean(3*n)-F(k, n)*(mean(3*n)-mean(2*n))
                self.assertEqual(t**j*weighted-raw, F(j*n*n, k*l)*curved)
                self.assertEqual(t**j*bottom-lower, F(j*n, l)*(mean(j)-mean(2*n)))
                self.assertEqual(curved > 0, t > 1)
                left = (mean(j)-mean(2*n))/l
                right = (mean(j)-mean(3*n))/k
                amp = t**(-j)
                self.assertEqual(bottom - amp*lower, amp*n*j*left)
                self.assertEqual(weighted + bottom - amp*(raw + lower), amp*n*j*right)
                self.assertEqual(0 < left < right, t > 1)
                for r in [F(1), F(3, 2), F(4)]:
                    d, c = r**(3*n), r**(2*n)
                    self.assertEqual((r*t)**n * (r*t)**(-l), r**(-k) * t**(-k))
                    interval = d*raw+(d-c)*lower
                    change = r**(-j)*(d*weighted+(d-c)*bottom)
                    self.assertEqual(interval, n*(((r*t)**(3*n)-d)/(3*n)
                                                  - ((r*t)**(2*n)-c)/(2*n)))
                    self.assertEqual(change, n*((r**(-k)-(r*t)**(-k))/k
                                                - (r**(-l)-(r*t)**(-l))/l))
                    if t == 1:
                        self.assertEqual((interval, change), (0, 0))
                    else:
                        self.assertLess((r*t)**(-j)*interval, change)
                        self.assertLess(change, r**(-j)*interval)

    def test_total_on_emitted_points(self):
        # Use actual outputs x=(1+y²)^3 on one axis. For even a all
        # readings are rational. For odd a check the squared comparison.
        for a, b in [(3, 1), (4, 1), (6, 2), (8, 3), (11, 5)]:
            Y, B = F(2*b, 3*a-6*b), F(2*b, 3*a-4*b)
            Z = Y-B
            self.assertGreater(Z, 0)
            for tolerance in [F(10), F(1, 10), F(1, 10**12)]:
                y = Y/tolerance
                x = (1+y*y)**3
                h = 1+x*x
                D = h**3
                self.assertGreater(D, y*y)
                R2 = 1/D**(a-2*b)
                self.assertLess(R2*Y*Y, tolerance*tolerance)
                self.assertTrue(0 < R2*(Y-B/h**b)**2 < tolerance*tolerance)
                if a % 2 == 0:
                    R = D**(b-a//2)
                    S = R/h**b
                    A = Y*(1-R)-B*(1-S)
                    self.assertEqual(Z-A, R*Y-S*B)
                    self.assertTrue(0 < Z-A < R*Y < tolerance)

    def test_upper_square_ratio(self):
        # The same test works for either coefficient, including closed
        # endpoints and two independent choices inside the window.
        for r in [F(1, 100), F(1, 2), F(9, 10), F(999999, 1000000)]:
            p = (1 + 2*r)/(2 + r)
            d = p-r
            self.assertTrue(0 < d and r < p < 1)
            self.assertEqual(r*p + 2*d, 1)
            for a, b in [(3, 1), (5, 2), (8, 2), (9, 4)]:
                # Use a rational square as the reciprocal of the original
                # form diagonal so both readings are exact fractions.
                u = 1 - (1-p)/(6*a+1)
                v = u**(3*a)
                h = 1/u**(2*b)
                self.assertTrue(p < v*v < v < 1)
                raw = (h-1)**2*(2*h+1)/6
                double = (h*h-1)**2*(2*h*h+1)/6
                self.assertGreater(double, 4*raw)
                R, S = v*h**3, v*h**2
                Y, B = F(2*b, 3*a-6*b), F(2*b, 3*a-4*b)
                first = Y*(1-R)-B*(1-S)
                second = Y*(1-R*R)-B*(1-S*S)
                self.assertEqual(second-(1+R)*first, (R-S)*(1-S)*B)
                self.assertEqual(second-(1+S)*first, (R-S)*(1-R)*Y)
                for c in [1+R, 1+S]:
                    residuals = [y-c*x for x in [v*raw, first, raw]
                                 for y in [v*v*double, second, double]]
                    self.assertGreater(min(residuals), r*max(residuals))

    def test_upper_reading_detects_competing_totals(self):
        # Find one shell distinguishing each rival, without a limiting sequence.
        for a, b in [(3, 1), (5, 2), (9, 4), (18, 3)]:
            n, j = 2*b, 3*a
            k, l = j-3*n, j-2*n
            y, bottom = F(n, k), F(n, l)
            for scale in [F(-2), F(0), F(1, 3), F(1), F(999, 1000), F(1001, 1000), F(3)]:
                for offset in [F(-1, 9), F(0), F(1, 10**6)]:
                    if offset:
                        delta = min(F(1, 4*j), abs(offset)/(2*(1+abs(scale))*n*n))
                    elif scale < 1:
                        delta = min(F(1, 4*j), (1-scale)/(2*j))
                    elif scale > 1:
                        delta = (1-1/scale)/(2*j)
                    else:
                        delta = F(1, 4*j)
                    u = 1-delta
                    q = u**j
                    raw = (1-u**n)**2*(2+u**n)/(6*u**(3*n))
                    upper = (1-u**k)*y - (1-u**l)*bottom
                    trial = (1-u**k)*(scale*y+offset) - (1-u**l)*scale*bottom
                    self.assertEqual(trial-scale*upper, (1-u**k)*offset)
                    self.assertLess(raw/(1-u**k), n*n*delta)
                    self.assertLess(q*raw, upper)
                    self.assertLess(upper, raw)
                    self.assertEqual(q*raw <= trial <= raw, offset == 0 and scale == 1)

    def test_geometric_mean_slopes(self):
        for t in [F(101, 100), F(3, 2), F(9)]:
            for x in (t, 1/t):
                previous = None
                for m in range(1, 65):
                    slope = (x**(m+1)-1)/(m+1) - (x**m-1)/m
                    if m == 1:
                        self.assertEqual(2*slope, (x-1)**2)
                    else:
                        self.assertEqual((m+1)*slope, (m-1)*previous+(x-1)**2*x**(m-1))
                        self.assertEqual(slope > previous, x > 1)
                        self.assertEqual(slope < previous, x < 1)
                    self.assertEqual(2*slope < (x-1)**2*x**m, x > 1)
                    previous = slope

    def test_match_and_composition_are_distinct(self):
        for a, b in [(3, 1), (6, 2), (7, 3)]:
            k, l, n = 3*a-6*b, 3*a-4*b, 2*b
            def check(u, y, lower):
                r, s = u**k, u**l
                return r*k*y == s*l*lower + (r-s)*n
            def loss(u, y, lower):
                f = (1-u**l)*lower
                return (1-u**k)*y - f, f
            y, lower = F(n, k), F(n, l)
            if a == 3*b:
                self.assertEqual((y, lower, y-lower), (F(2, 3), F(2, 5), F(4, 15)))
            for scale in [F(1), F(2), F(0)]:
                top, bottom = scale*y, scale*lower
                self.assertTrue(check(F(1), top, bottom))
                for u, v in [(F(1, 2), F(3, 5)), (F(7, 8), F(7, 8))]:
                    self.assertEqual(check(u, top, bottom), scale == 1)
                    r, s = u**k, u**l
                    first, f = loss(u, top, bottom)
                    second, g = loss(v, top, bottom)
                    self.assertEqual(loss(u*v, top, bottom),
                                     (first + r*second + (r-s)*g, f+s*g))
                    if scale:
                        self.assertNotEqual(loss(u*v, top, bottom)[0], first + r*second)

    def test_balance_defect_and_concatenation(self):
        for root in [F(10, 9), F(3, 2), F(4)]:
            for a, b in [(1, 1), (2, 1), (3, 1), (7, 3)]:
                r, s = root**(6*b-3*a), root**(4*b-3*a)
                v = r-s
                q = 1-root**(-2*b)
                self.assertEqual(v, r*q)
                def block(n):
                    return q*sum((r**i - s**i for i in range(n)), F(0))
                for k in [0, 1, 2, 6]:
                    for n in [0, 1, 4]:
                        self.assertGreaterEqual(block(k+n), block(k)+r**k*block(n))
                        if a <= 2*b:
                            self.assertGreaterEqual(block(k+n), block(k)+block(n))
                if a <= 2*b:
                    continue
                lower = q/(1-s)
                z = v*lower/(1-r)
                combined = r**2*z+(r**2-s**2)*lower
                self.assertEqual(z-combined, q*v)
                self.assertNotEqual(z, combined)
                for n in [0, 1, 4]:
                    self.assertLess(z-block(n+n), 2*r**n*z)

    def test_composition_and_calibration(self):
        for h in [F(1), F(13, 11), F(2), F(37)]:
            for k in [F(2), F(8, 7), F(9)]:
                d, c, j = h**3, h**2, h**3 - h**2
                a, b, i = k**3, k**2, k**3 - k**2
                self.assertEqual(d * i + b * j, (h*k)**3 - (h*k)**2)
                self.assertEqual(d * i + b * j, a * j + c * i)
                self.assertNotEqual(d * i + b * (j+1), a * (j+1) + c * i)
                self.assertEqual((1 - 1/(h*k)) - (1 - 1/h), (1 - 1/k)/h)

    def test_balance_and_partial_sums(self):
        for root in [F(8, 7), F(2), F(3)]:
            h = root ** 2
            for a, b in [(1, 1), (2, 1), (3, 1), (4, 2), (5, 2), (7, 3)]:
                width = 1 - 1/h**b
                amp = 1/root**3
                r, s = h**(3*b) * amp**a, h**(2*b) * amp**a
                v = r - s
                self.assertEqual(v, r * width)
                self.assertEqual(r < 1, a > 2*b)
                if a <= 2*b:
                    continue
                y = width/(1-s)
                z = v*y/(1-r)
                self.assertEqual(z, r*z + v*y)
                self.assertEqual(y, s*y + width)
                self.assertGreater(z, 0)
                for n in [0, 1, 2, 5, 9]:
                    partial = sum(width*(r**j - s**j) for j in range(n))
                    self.assertEqual(partial + r**n*z + (r**n - s**n)*y, z)

    def test_cold_outputs_and_positive_finite_response(self):
        # At y with radius r the first diagonal is (1+r)^3.
        # At that output, h=1+(1+r)^6. Test by exact squares.
        for r in [F(0), F(1, 17), F(1), F(7, 3)]:
            h = 1 + (1 + r) ** 6
            d, j = h ** 3, (h - 1) * h ** 2
            self.assertGreater(d, 2)
            for m in [1, 2, 7]:
                self.assertGreater(d ** m, m)
                for b in [1, 2, 3]:
                    a = 2 * (m + 1) * b + 1
                    squared = (m * j) ** (2 * b) / d ** a
                    self.assertGreater(squared, 0)
                    self.assertLess(squared, 1)

    def test_countergain_at_unit(self):
        # Changing the order to one finite ratio for all count gains fails.
        for a, b in [(0, 1), (1, 2), (3, 1), (9, 2), (31, 1)]:
            m = 8 ** a
            self.assertGreaterEqual(m ** (2 * b), 8 ** a)

    def test_strict_boundary_at_origin_output(self):
        # The origin emits the unit. Its shell has D=8, J=4.
        self.assertEqual((2 * 4) ** 2, 8 ** 2)
        self.assertLess((2 * 4) ** 2, 8 ** 3)

    def test_matched_and_crossed_peak_contacts(self):
        # The two matched contacts lose the stage. At crossed positions
        # the partner denominator is nonzero in both orders.
        def cell(a, b):
            z = a*b
            return (1+z)**3, (F(1)/(1-z)**3 if z != 1 else F(0))

        peaks = [F(1)]
        for _ in range(3):
            peaks.append((1+peaks[-1]**2)**3)
        self.assertEqual(peaks[:3], [1, 8, 65**3])
        self.assertEqual(cell(*cell(1, 1)), (1, 1))
        for i, x in enumerate(peaks):
            z = 1/x
            self.assertEqual(cell(x, z), (8, 0))
            self.assertEqual(cell(8, 0), (1, 1))
            self.assertEqual((z*z)/(1+z*z), 1/(1+x*x))
            for j, y in enumerate(peaks):
                self.assertEqual(cell(y, z)[1] == 0, i == j)
                self.assertEqual(cell(x, 1/y)[1] == 0, i == j)
                if i < j:
                    self.assertGreater(1/(2*(1+x*x)), 1/(2*(1+y*y)))
                    self.assertLess(cell(y, z)[1], 0)
                    self.assertGreater(cell(x, 1/y)[1], 0)


    def test_independent_crossed_order(self):
        # Check both orientations and the pole without float arithmetic.
        def cell(a):
            return (1+a)**3, F(1)/(1-a)**3 if a != 1 else F(0)

        def modes(x):
            m = x*x
            p, q, j = 1/m, 2*m/(m+3), 2/(3*m+1)
            a = m+p+q+j
            t, s = m/(2*(1+m)), 1/(2*(1+m))
            u = t*(m+q)+s*(p+j)
            v = t*(2+m+q)+s*(2+p+j)
            return t, s, a+F(5, 3), 2*a, (1+m)*(1+p)*(1+q)*(1+j), u, v

        peaks = [F(1)]
        for _ in range(4):
            peaks.append((1+peaks[-1]**2)**3)
        self.assertEqual(cell(F(1, 8)), (F(729, 512), F(512, 343)))
        self.assertEqual(cell(F(8)), (729, F(-1, 343)))
        for i, x in enumerate(peaks):
            t, s, lo, hi, n, u, v = modes(x)
            for j, y in enumerate(peaks):
                a, b = cell(x/y)
                c, d = cell(y/x)
                ratio = (x/y)**3
                self.assertEqual((a, d), (ratio*c, -ratio*b))
                self.assertEqual(a*b+c*d, 0)
                self.assertEqual((b == 0, d == 0), (i == j, i == j))
                # The prefix of peaks is a subset of all retained rows.
                # A full-collection proof is required for absence.
                missing = not any(cell(w/y)[1] == 0 for w in peaks[:i+1])
                tt, ss, low, high, nn, uu, vv = modes(y)
                for decision in (missing, a < c, b > 0, d < 0, hi < low, n < nn,
                                 t < tt, ss < s, u < uu, v < vv):
                    self.assertEqual(decision, i < j)
                self.assertEqual(high < lo, j < i)


    def test_single_blank_restrictions(self):
        # A small rational plane. A transverse displacement splits a
        # contact and the unique maximum yields a single point at equality.
        def dot(x, y):
            return sum(a*b for a, b in zip(x, y))

        def nearest(rows):
            m = max(dot(x, x) for x in rows)
            return {tuple(a/m for a in x) for x in rows if dot(x, x) == m} if m else set()

        for x in [(F(3, 5), F(4, 5)), (F(-2), F(1, 3)), (F(7, 4), F(-5, 8))]:
            m = dot(x, x)
            z = tuple(a/m for a in x)
            perp = -x[1], x[0]
            rows = {x, tuple(a/3 for a in x), (F(0), F(0))}
            self.assertEqual(nearest(rows), {z})
            self.assertEqual(len(nearest(rows | {perp})), 2)
            self.assertEqual(dot(x, z), 1)
            split = {tuple(a+b*sign for a, b in zip(z, perp)) for sign in [-1, 1]}
            self.assertEqual(len(split), 2)
            for point in split:
                self.assertEqual(dot(x, point), 1)
                self.assertEqual(dot(point, point), 1/m+m)
            q = 1/(1+m)
            d = (1+m)**3
            self.assertEqual(d, 1/(1-m/(1+m))**3)
            self.assertEqual(1/d, q**3)
            full = rows | {((1+dot(a, b))**3, F(0)) for a in rows for b in rows}
            diagonal = (d, F(0))
            self.assertTrue({diagonal}.isdisjoint(rows))
            target = {(q**3, F(0))}
            self.assertEqual(nearest(full), target)
            self.assertEqual(nearest({diagonal}), target)
            for V in [rows, {diagonal}, full, full - {diagonal}, {x, diagonal}]:
                self.assertEqual(nearest(V) == target, diagonal in V)

    def test_single_blank_successor(self):
        def step(q):
            return q**6/(1+q**6)

        self.assertEqual(step(F(1, 2)), F(1, 65))
        self.assertEqual(step(F(1)), F(1, 2))  # excluded endpoint
        probes = [F(1, 65), F(1, 3), F(1, 2), F(2, 3), F(99, 100)]
        for q in probes:
            t = step(q)
            self.assertTrue(0 < t < min(q, F(1, 2)))
            self.assertEqual(t/(1-t), q**6)
            for other in probes:
                self.assertEqual(step(other) < t, other < q)
                self.assertEqual(step(other) == t, other == q)

        def observation(q):
            m = (1-q)/q
            a = m+1/m+2*m/(m+3)+2/(3*m+1)
            return (1-q)/2, q/2, a+F(5, 3), 2*a

        qs = [F(1, 2)]
        for _ in range(4):
            qs.append(step(qs[-1]))
        obs = [observation(q) for q in qs]
        self.assertEqual(obs[0][:2], (F(1, 4), F(1, 4)))
        self.assertEqual(obs[1][:2], (F(32, 65), F(1, 130)))
        for i, (_, s, _, hi) in enumerate(obs):
            for j, (tt, ss, low, _) in enumerate(obs):
                self.assertEqual((2*s)**6*tt == ss, i+1 == j)
                middle = any(hi < left and right < low for _, _, left, right in obs)
                self.assertEqual(hi < low and not middle, i+1 == j)


    def test_joint_label_recovery(self):
        # Conjugate reciprocation, including a nonreal pair of cubes.
        from itertools import combinations, permutations

        def mate(z):
            x, y = z
            r = x*x+y*y
            return (x/r, y/r) if r else z

        zero = (F(0), F(0))
        sample = [zero, (F(1), F(0)), (F(8), F(0)), (F(-2), F(2))]
        labels = set(sample) | {mate(x) for x in sample}

        def contact(a, b):
            x, y = a
            s, t = b
            return x*s+y*t == 1 and y*s == x*t

        def unit_test(a, b):
            def diagonal(z):
                return (1+sum(v*v for v in z))**3
            # The partner output is zero exactly at contact.
            return (diagonal(a) == 1 and diagonal(b) == 1) or contact(a, b)

        candidates = []
        for image in permutations(labels):
            test = dict(zip(labels, image))
            if all(test[test[a]] == a and (a == zero or contact(a, test[a])) for a in labels):
                candidates.append(test)
        self.assertEqual(candidates, [{a: mate(a) for a in labels}])
        for i in range(len(labels)+1):
            for rows in combinations(labels, i):
                hits = {t for t in labels if any(unit_test(a, t) for a in rows)}
                raw = {t for t in labels if any(contact(a, t) for a in rows)}
                self.assertEqual({mate(t) for t in hits}, set(rows))
                self.assertEqual({mate(t) for t in raw}, set(rows)-{zero})

    def test_cell_replacement(self):
        # Rational representatives of matched rows. The sampled cells
        # include two perpendicular directions, plus their reversals.
        def paired(rows):
            compact = {(1+x*y)**3 for x in rows for y in rows}
            matched = set()
            for x in rows:
                r = x*x
                a, b = x/(1+r), r/(1+r)
                self.assertEqual(a*a+b*b, r/(1+r))
                self.assertEqual(1/(1-a*a-b*b)**3, (1+r)**3)
                matched.update([(a, b), (-b, a), (-a, -b), (b, -a)])
            partner = {1/(1-a*c-b*d)**3 for a, b in matched for c, d in matched}
            return compact | partner

        zero, unit = F(0), F(1)
        rows = {unit}
        self.assertEqual(paired(rows), {unit, F(8), F(8, 27)})
        self.assertNotIn(zero, paired(rows))
        for _ in range(2):
            updated = paired(rows)
            self.assertEqual(updated, paired(rows | {zero}))
            contacts = {zero for x in rows for y in rows if x*y == 1}
            self.assertEqual(contacts, {zero})
            self.assertTrue(rows < updated | contacts)
            self.assertEqual(max(updated), (1+max(rows)**2)**3)
            self.assertNotIn(max(updated), rows)
            rows = updated | contacts

    def test_measured_partition_first_law(self):
        def readings(a, b):
            t = F(b, a)
            x, w = 1/(1-2*t), 3/(3-4*t)
            # Compute the raw total directly from the count rates.
            z = F(4*b*b, 3*(a-2*b)*(3*a-4*b))
            self.assertEqual(6*z, (x-1)*(w-1))
            return t, z, x, w, t*(x+w)

        samples = [readings(a, b) for a, b in [(3, 1), (4, 1), (7, 2), (9, 1), (11, 5), (6, 2)]]
        self.assertEqual(samples[0], samples[-1])
        for T, hot, x, w, U in samples:
            for S, cold, y, z, V in samples:
                if S >= T:
                    continue
                h, change = T-S, U-V
                d = (x+w)-(y+z)
                c, f = T/S, x*w/(y*z)
                first, second = c*x/y, c*w/z
                l = 2-1/first-1/second
                t = first+second-2
                self.assertEqual(hot/cold, first*second)
                self.assertEqual(hot/cold, c*c*f)
                self.assertNotEqual(hot/cold, f)
                self.assertEqual((T*S*l, T*S*t), (h*V, h*U))
                self.assertEqual((T*(d+l), S*(d+t)), (change, change))
                self.assertEqual(change, h*(x*y+w*z))
                self.assertEqual(T*S*(t-l), h*change)
                self.assertGreater(t, l)
                if (T, S) == (F(1, 3), F(1, 4)):
                    self.assertEqual((hot, cold, hot/cold), (F(4, 15), F(1, 12), F(16, 5)))
                    self.assertEqual((l, t, change, change/h), (F(7, 8), F(8, 5), F(29, 40), F(87, 10)))


    def test_measured_exchange(self):
        def mode(t):
            x, w = 1/(1-2*t), 3/(3-4*t)
            return x, w, t*(x+w), (x-1)*(w-1)/6

        def state(m):
            n = 2*(1+m)
            return F(m, n), F(1, n)

        def check_gain(t, s):
            x, w, u, z = mode(t)
            y, v, cold, z0 = mode(s)
            first, last = t*x/(s*y), t*w/(s*v)
            self.assertEqual(first*last, z/z0)
            d = x+w-y-v
            lower = d+2-1/first-1/last
            upper = d+first+last-2
            self.assertEqual((t*lower, s*upper), (u-cold, u-cold))
            return u-cold, x*y+w*v

        m = 1
        stages = []
        for _ in range(4):
            stages.append(m)
            m = (1+m)**6
        for i, m in enumerate(stages):
            T, S = state(m)
            for n in stages[i+1:]:
                t, s = state(n)
                h = t-T
                self.assertGreater(h, 0)
                self.assertEqual(h, S-s)
                gain, outer = check_gain(t, T)
                loss, inner = check_gain(S, s)
                delta = mode(t)[2]+mode(s)[2]-mode(T)[2]-mode(S)[2]
                self.assertGreater(delta, 0)
                self.assertEqual(delta, gain-loss)
                self.assertEqual((gain, loss), (h*outer, h*inner))
                self.assertGreater(outer, inner)
                self.assertGreater(inner, 0)


    def test_paired_blank_from_inverse_shifts(self):
        # Work in Q[sqrt(-3)] with rational pairs.
        def mul(u, v):
            a, b = u
            c, d = v
            return a*c-3*b*d, a*d+b*c

        def conj(u):
            return u[0], -u[1]

        def norm(u):
            return mul(u, conj(u))[0]

        def inverse(u):
            return tuple(t/norm(u) for t in conj(u))

        def shift(u):
            return 1-u[0], -u[1]

        def cube(u):
            return mul(u, mul(u, u))

        one = F(1), F(0)
        for sign in (-1, 1):
            v = F(1, 2), F(sign, 2)
            self.assertEqual(cube(v), (-1, 0))
            p = tuple(t/2 for t in v)
            a = shift(p)
            b = inverse(a)
            q = shift(b)
            self.assertEqual(mul(a, b), one)
            self.assertEqual(mul(v, a), conj(a))
            self.assertEqual((norm(p), norm(q)), (F(1, 4), F(1, 3)))
            d = (1+1)**3
            h, m = F(1, 2), F(d*d, 1+d*d)
            self.assertLess(norm(p), h*m)
            self.assertLess(norm(q), h*m)
            self.assertGreater(norm(q), h*h)
            x, y = inverse(cube(shift(p))), inverse(cube(shift(q)))
            self.assertEqual(mul(x, y), one)
            self.assertEqual(mul(x, conj(y)), (-1, 0))
            self.assertNotEqual(mul(x, y), mul(x, conj(y)))
            # Check the simultaneous second-step obstruction by expanding
            # the square on both branches of h^3 = -1.
            for h in (v, (F(-1), F(0))):
                self.assertEqual(norm(h), 1)
                self.assertLessEqual(norm((1+h[0], h[1])), 3)
                for z in (a, b, p, q, x, y, one):
                    diff = z[0]-h[0], z[1]-h[1]
                    square = 7*z[0]-4*(1+h[0]), 7*z[1]-4*h[1]
                    slack = 4*norm(shift(z))-1 + 4*norm(diff)-norm(z)
                    self.assertEqual(7*slack, norm(square)+49-16*norm((1+h[0], h[1])))
                    self.assertGreater(slack, 0)

    def test_energy_at_contact(self):
        m = F(1)
        for i in range(1, 6):
            self.assertGreaterEqual(m, i)
            for r in (m, 1/m):
                t = r/(2*(1+r))
                x, w = 1/(1-2*t), 3/(3-4*t)
                z = (x-1)*(w-1)/6
                energy = t*(x+w)
                self.assertEqual(2*energy+3*z, 2*r)
                self.assertLess(r/2, energy)
                self.assertLess(energy, r)
            for g in (1, i, m):
                self.assertLess(g*energy, 1)
                self.assertGreater(g*energy, 0)
            m = (1+m)**6


    def test_two_trace_branches(self):
        # Rational complex u with nonnegative trace of u and u^2.
        def mul(a, b):
            x, y = a
            s, t = b
            return x*s-y*t, x*t+y*s

        def cube(a):
            return mul(mul(a, a), a)

        def norm(a):
            return a[0]*a[0]+a[1]*a[1]

        def conj(a):
            return a[0], -a[1]

        def emit(a, gain):
            n, g = norm(a), 2*a[0]-1
            self.assertGreaterEqual(gain*g, 1)
            r = 2*n*gain+1
            m = r/(1+r)
            p = (1-a[0]/n, a[1]/n)
            self.assertEqual(n*norm(p)+g, n)
            self.assertLess(norm(p), m*m)
            self.assertEqual(mul(a, (1-p[0], -p[1])), (1, 0))
            return cube(a)

        branches = set()
        for i in (0, 1, 3, 4, 5, 6, 7, 8, 16, 73):
            for j in range(-i, i+1):
                u = F(i, 8), F(j, 8)
                n = norm(u)
                z = cube(mul(u, u))
                a = 1+z[0], z[1]
                self.assertEqual(norm(z), n**6)
                if 2*n*n <= 1:
                    branches.add("small")
                    self.assertLessEqual(8*norm(z), 1)
                    self.assertLessEqual(norm(a), 4)
                    self.assertEqual(emit(a, 4), cube(a))
                else:
                    branches.add("large")
                    t = 2*u[0]
                    self.assertGreaterEqual(t**4, 2)
                    gain = 15 if t <= 2 else 1
                    p, q = emit(u, gain), emit(conj(u), gain)
                    self.assertEqual(mul(p, conj(q)), z)
        self.assertEqual(branches, {"small", "large"})

    def test_count_recovered_from_energy(self):
        for i in range(1, 20):
            for m in (F(i), F(i**4)):
                s = 1/(2*(1+m))
                c = s*(1/(1-2*s)+3/(3-4*s))
                for q in (F(0), c/2, c, (c+1/m)/2, 1/m, 2/m):
                    if c < q:
                        self.assertGreater(2*m*q, 1)
                    if i*q > 1:
                        self.assertLess(c, q)
                for g in (F(1, 100), 1/c, m, 2*m, 3*m):
                    if g*c < 1:
                        self.assertLess(g, 2*m)
                    if g < i:
                        self.assertLess(g*c, 1)


    def test_local_split_needs_the_return(self):
        # Rows 0 and 1 agree on A_0 but the test 1 separates them.
        # Every direction contains 2, whose row is live. No positive
        # row is silent on any direction with a positive diagonal.
        rows = [{0, 1}, {0}, {2}]
        views = [{i for i, r in enumerate(rows) if r == s or not r & s} for s in rows]
        self.assertEqual(rows[0] & views[0], rows[1] & views[0])
        self.assertEqual(rows[0] - rows[1], {1})
        self.assertNotIn(1, views[0])
        self.assertEqual(set.intersection(*views), {2})
        self.assertTrue(all(rows))
        for e, view in enumerate(views):
            if e in rows[e]:
                self.assertTrue(all(r & view for r in rows))
        # With no generators all links fix both slots, so the
        # positive entry at (0,1) cannot return through a common label.
        self.assertNotIn(0, set.intersection(*views))

    def test_equal_projections_can_miss_the_peak(self):
        # Unit shell. The matched vectors are these signed axes
        # divided by sqrt(2). Their pairings are exact rationals.
        axes = [(1, 0), (-1, 0), (0, 1), (0, -1)]
        outputs = {}
        for x, y in ((x, y) for x in axes for y in axes):
            pairing = F(x[0]*y[0]+x[1]*y[1], 2)
            value = (1-pairing)**-3
            self.assertEqual(value == 8, x == y)
            outputs.setdefault((x[0]**2, y[0]**2), set()).add(value)
        self.assertEqual(outputs, {(0, 0): {8, F(8, 27)}, (1, 1): {8, F(8, 27)},
                                   (0, 1): {1}, (1, 0): {1}})

    def test_projection_reports_as_rows(self):
        for m in (0, 1, 2, 5, 64):
            h = m + 1
            reports = [(i, j) for i in range(h) for j in range(h)]
            index = {h*i+j: (i, j) for i, j in reports}
            t, q = F(1, h), F(m, h)
            self.assertEqual(q+t, 1)
            for a in range(h):
                self.assertEqual(t*a+t*(m-a), q)
            matches = sum(i == j for i, j in reports)
            self.assertEqual(matches, h)
            self.assertEqual(F(matches, len(reports)), t)
            self.assertEqual(F(len(reports)-matches, len(reports)), q)
            self.assertEqual(len(index), len(reports))
            self.assertEqual(set(index), set(range(h*h)))
            for t, pair in index.items():
                self.assertEqual(divmod(t, h), pair)
            # Names may be repeated or permuted. Only the two projections enter.
            names = [(i, k) for i in reversed(range(h)) for k in range(1 + i % 3)]
            self.assertEqual(set(index), {h*i+j for i, _ in names for j, _ in names})
            self.assertEqual(set(reports),
                             {(i, j) for i in range(h) for j in range(h)
                              if 0 <= m-i and 0 <= m-j})

    def test_two_shell_spacing_tests(self):
        def read(m):
            h = 1+m
            return m*h*h, (h*h-1)/2, m*m*(3+2*m)/6
        for m in [F(0), F(1, 64), F(1, 2), F(1), F(7, 3), F(64)]:
            h = m+1
            j, f, a = read(m)
            J, g, d = read(h)
            self.assertEqual(J-j, h+3*h*h)
            self.assertEqual(g-f-h, F(1, 2))
            self.assertEqual(h*h-(d-a), F(1, 6))
            for endpoint in (F(0), m, m+F(1, 2), h-F(1, 107), h, h+F(1, 107), h+1):
                k, _, b = read(endpoint)
                self.assertEqual(k-j == h+3*h*h, endpoint == h)
                self.assertEqual(b-a+F(1, 6) == h*h, endpoint == h)
            for side in (F(0), h/2, h-F(1, 17), h, h+F(1, 17), 2*h):
                self.assertEqual(side+3*side**2 == J-j, side == h)
            # Without the nonnegative side condition a second sign survives.
            x = -h-F(1, 3)
            self.assertEqual(x+3*x*x, J-j)

    def test_projection_prefix_and_peak(self):
        singles = pairs = 0
        for m in range(66):
            h = m+1
            self.assertEqual(singles+F(m, 2), F(h*h-1, 2))
            self.assertEqual(pairs-F(m, 6), F(m*m*(3+2*m), 6))
            self.assertEqual(singles+3*pairs, m*h*h)
            if m == 64:
                self.assertEqual((singles, pairs), (2080, 89440))
            singles += h
            pairs += h*h
        m = 1
        for _ in range(4):
            c = (1+m)**2
            s = F(1, 2*(1+m))
            outer = F(m, 2*(m+1))
            shift = 2*outer+2*s+4*outer/3+4*s/3
            self.assertEqual(shift, F(5, 3))
            interval = c-F(1, 6)
            self.assertEqual(2*interval+2, 2*c+shift)
            self.assertEqual(c*(2*s)**2, 1)
            self.assertEqual(c**3, ((1+m)**3)**2)
            self.assertEqual(s+F(m, 2*(1+m)), F(1, 2))
            m = c**3


    def test_span_starts_are_forced(self):
        # Test all subsets of possible starts on a refined rational
        # mesh. Intervals are continuous and sorted by their starts.
        from itertools import combinations
        for m in [F(0), F(1, 2), F(1), F(3, 2), F(2), F(5, 2), F(3)]:
            q = m/(1+m)
            # Independent perpendicular comparisons at q and 1.
            cells = [(x, 1-(q-x)) for x in
                     (F(i, 4)/(1+m) for i in range(int(4*m)+1))]
            self.assertEqual({y-x for x, y in cells}, {1/(1+m)})
            covers = []
            for size in range(1, len(cells)+1):
                for trial in combinations(cells, size):
                    if trial[0][0] != 0 or trial[-1][1] != 1:
                        continue
                    if all(y == z for (_, y), (z, _) in zip(trial, trial[1:])):
                        covers.append([x for x, _ in trial])
            if m.denominator == 1:
                self.assertEqual(covers, [[i/(1+m) for i in range(int(m)+1)]])
            else:
                self.assertEqual(covers, [])

    def test_span_endpoints_and_successors(self):
        m = 1
        for _ in range(4):
            h = m+1
            q, t = F(m, h), F(1, h)
            self.assertEqual(q+t, 1)
            self.assertEqual(1-(q-0), 2*F(1, 2*h))
            self.assertEqual(q, 2*F(m, 2*h))
            self.assertEqual(q, 1-t)
            self.assertEqual(t*h, 1)
            self.assertEqual(q*t, t**2*m)
            # A shifted interior reading can be a geometrically valid
            # start but cannot join an exact cover of this unit.
            a = t/2
            self.assertTrue(0 < a < t < 1-(q-a) <= 1)
            self.assertEqual((1-(q-a))-a, t)
            self.assertEqual(a/t, F(1, 2))
            n = h**6
            self.assertGreater(n, m)
            self.assertEqual(F(1, 1+n), t**6/(1+t**6))
            m = n

    def test_peak_codes_and_extra_readings(self):
        # No assignment of the two count labels to three distinct
        # readings can answer the peak question on all ordered pairs.
        from itertools import product
        labels = [F(0), F(1, 2), F(1)]
        for tags in product(range(2), repeat=len(labels)):
            pairs = [(i, j) for i, a in enumerate(labels) for j, b in enumerate(labels)
                     if tags[i] == tags[j] and a != b]
            self.assertTrue(pairs)
            i, j = pairs[0]
            self.assertEqual((tags[i], tags[i]), (tags[i], tags[j]))
            self.assertNotEqual(labels[i], labels[j])
        # Signed matched axes give the extreme projection labels.
        # The midpoint can also emit the peak, via (1/2,1/2).
        y = (F(1, 2), F(1, 2))
        self.assertEqual(sum(t*t for t in y), F(1, 2))
        self.assertEqual(2*y[0]**2, labels[1])
        self.assertEqual((1-sum(t*t for t in y))**-3, 8)


    def test_mixed_and_separate_partitions(self):
        # An exact chain on either sphere must advance by its
        # complement. The one step from each always closes.
        for h in range(2, 26):
            for j in range(1, h):
                q = F(j, h)
                t = 1-q
                self.assertEqual(1-(q-0), t)
                self.assertEqual(1-(t-t), 1)
                self.assertEqual(1-(t-0), q)
                self.assertEqual(1-(q-q), 1)
                self.assertEqual((1/q).denominator == (1/t).denominator == 1, q == t)
        m = 1
        for stage in range(1, 5):
            p = F(1, m)
            q, t = F(m, 1+m), p/(1+p)
            self.assertEqual(t+q, 1)
            self.assertEqual(t*m, q)
            self.assertEqual(q*p, t)
            self.assertEqual((1/t).denominator, 1)
            self.assertEqual((1/q).denominator == 1, stage == 1)
            self.assertEqual(q == t, stage == 1)
            self.assertEqual(t < q, stage > 1)
            m = (m+1)**6


    def test_tally_calibration_from_two_grids(self):
        # Tally actual ranges, without the cumulative polynomial.
        def count(h):
            grids = [range(i) for i in range(1, h)]
            return (sum(len(g) for g in grids),
                    sum(1 for g in grids for _ in g for _ in g))

        side = 2
        c, d = side**2, side**3
        j = d-c
        l = side*side-1
        t, u = count(side)
        v, w = count(side*side)
        self.assertEqual((t, u, v, w), (1, 1, 6, 14))
        lower = F(v-l*t, 1+c-l)
        upper = F(w-l*u-j*lower, 1+d-l)
        self.assertEqual((lower-t, u-upper), (F(1, 2), F(1, 6)))
        # Drop the transfer. A different correction would be required.
        wrong = F(w-l*u, 1+d-l)
        self.assertNotEqual(wrong, upper)
        for a in [0, F(-1, 2), F(1, 2), 1]:
            for b in [0, F(1, 6), F(-1, 6), u-wrong, 1]:
                f, g = t+a, u-b
                single = f+c*f == v+l*a
                pair = g+d*g+j*f+l*b == w
                self.assertEqual(single and pair, (a, b) == (F(1, 2), F(1, 6)))
        for h in [F(1), F(3, 2), F(7, 4), F(3), F(21, 5)]:
            C, D = h*h, h**3
            J = D-C
            n = (C-1)*lower/(c-1)
            g = ((D-1)*upper+J*lower-j*n)/(d-1)
            self.assertEqual((n, g), ((C-1)/2, (h-1)**2*(2*h+1)/6))
            self.assertEqual(lower+c*n, n+C*lower)
            self.assertEqual(upper+d*g+j*n, g+D*upper+J*lower)
            # Every uniform rescaling still commutes on the two shells.
            for scale in [0, -1, 2]:
                self.assertEqual(scale*upper+d*(scale*g)+j*(scale*n),
                                 scale*g+D*(scale*upper)+J*(scale*lower))
                self.assertNotEqual((1+c-l)*scale*lower, v-l*t)

    def test_refinement_preserves_every_boundary(self):
        def cuts(h):
            return {F(i)/h for i in range(int(h)+1)}

        for den in range(1, 8):
            for num in range(14):
                m = F(num, den)
                h = 1+m
                for H in (F(j, 2) for j in range(2, 39)):
                    old, new = cuts(h), cuts(H)
                    self.assertEqual(old <= new, (H/h).denominator == 1)
                    self.assertEqual(1 in new and old <= new,
                                     H.denominator == 1 and (H/h).denominator == 1)
                    self.assertEqual(old <= new, 1/h in new)
        self.assertNotIn(F(1), cuts(F(3, 2)))
        self.assertTrue(cuts(F(3, 2)) < cuts(F(3)) < cuts(F(6)))

    def test_independent_tally_resolutions(self):
        def prefix(n):
            values = range(1, n)
            return sum(values), sum(i*i for i in values)

        def read(h, k):
            x = h*k
            self.assertEqual(x.denominator, 1)
            t, u = prefix(k)
            v, w = prefix(int(x))
            f, a = t+F(k-1, 2), u-F(k-1, 6)
            n = (v+F(x-1, 2)-f)/(k*k)
            g = (w-F(x-1, 6)-a-(k**3-k*k)*n)/k**3
            return g, n

        for h in [F(1), F(11, 10), F(3, 2), F(7, 4), F(2), F(17, 5), F(65)]:
            grids = [h.denominator*k for k in (1, 2, 3, 5, 7)]
            for k in grids:
                self.assertEqual(read(h, k), ((h-1)**2*(2*h+1)/6, (h*h-1)/2))
        self.assertEqual(read(F(3, 2), 2), (F(1, 6), F(5, 8)))
        for i in [2, 4, 10]:
            for j in [1, 3, 7]:
                self.assertEqual(read(F(2), j)[0]-read(F(3, 2), i)[0], F(2, 3))
        self.assertEqual(read(F(65), 2)[0]-read(F(2), 65)[0],
                         read(F(65), 1)[0]-read(F(2), 1)[0])

    def test_consecutive_grids_and_least_joint_refinement(self):
        for h in range(2, 24):
            H = 1+h**6
            product = h*H
            # Each old cut could be in the next grid only at an integral rank.
            self.assertEqual([i for i in range(h+1) if i*H % h == 0], [0, h])
            for j in range(1, h*4):
                x = j*H
                self.assertEqual(x % h == 0, x % product == 0)
            self.assertEqual(product**2, h**2*H**2)
        old = {F(i, 2) for i in range(3)}
        new = {F(i, 65) for i in range(66)}
        self.assertEqual(old & new, {0, 1})
        self.assertEqual(len(old | new), 67)
        self.assertEqual([n for n in range(1, 300)
                          if all((q*n).denominator == 1 for q in old | new)], [130, 260])
        self.assertEqual(130**2, 16900)


    def test_contact_cut_forces_the_four_ranks(self):
        for m in [*range(1, 19), 64, 65**6]:
            h = 1+m
            T, S = F(m, 2*h), F(1, 2*h)
            cuts = (2*T, 4*T/3, 2*S, 4*S/3)
            q, a, t, b = cuts
            u = t-b
            self.assertEqual(u, F(1, 3*h))
            self.assertEqual(q-a, m*u)
            self.assertEqual(tuple(z/u for z in cuts), (3*m, 2*m, 3, 2))
            self.assertEqual(sum(cuts), F(5, 3))
            self.assertEqual(sum(cuts)/u, 5*h)
            self.assertEqual(1/u**2, 9*h*h)
            self.assertEqual((1/(1-q), 1/(1-a), 1/(1-t), 1/(1-b)),
                             (h, F(3*h, m+3), F(h, m), F(3*h, 3*m+1)))
            # Test nonintegral candidate diagonals too. Reaching one
            # is not an input of the contact comparison.
            for scale in [F(i, 2) for i in range(2, 125)]+[F(3*h), F(6*h), F(3*h, 2)]:
                def hit(z):
                    return (scale*z).denominator == 1
                joint = hit(t) and hit(b)
                self.assertEqual(joint, hit(u))
                self.assertEqual(joint, all(hit(z) for z in (*cuts, F(1))))
                self.assertEqual(joint, (scale/(3*h)).denominator == 1)
                if joint and h < 100:
                    self.assertTrue(all(hit(i*u) for i in range(3*h+1)))
            self.assertNotEqual((h*b).denominator, 1)
            self.assertEqual((h*t).denominator, 1)
            # Repeating only the second cut at 3h/2 need not retain the first.
            self.assertEqual((F(3*h, 2)*b).denominator, 1)
            self.assertNotEqual((F(3*h, 2)*t).denominator, 1)

    def test_joint_refinement_is_local_to_two_peaks(self):
        from math import gcd
        first, second = 2, 65
        third = 1+second**6
        self.assertEqual(gcd(first, second), 1)
        self.assertEqual(gcd(second, third), 1)
        self.assertEqual(gcd(first, third), first)
        # Coprime adjacent grids do not extend to naive products
        # of all the grids in the history.
        self.assertEqual((second*third) % first, 0)
        self.assertLess(second*third, first*second*third)


    def test_window_codes_are_exact_step_ranges(self):
        from itertools import product
        for m, k in [(1, 1), (1, 2), (2, 1), (3, 1)]:
            g = 3*(m+1)*k
            q, a, t, b = (F(i*k, g) for i in (3*m, 2*m, 3, 2))
            def steps(end):
                return [i for i in range(g) if F(i+1, g) <= end]
            for ends in [(1,)*4, (1-q, 1-a, 1-t, 1-b), (q-a, q-a, t-b, t-b)]:
                slots = [steps(x) for x in ends]
                lengths = [len(s) for s in slots]
                self.assertEqual(lengths, [end*g for end in ends])
                first, second, third, last = lengths
                codes = set()
                for i, j, r, s in product(*slots):
                    left, right = second*i+j, last*r+s
                    code = third*last*left+right
                    pair1, pair2 = divmod(code, third*last)
                    self.assertEqual((*divmod(pair1, second), *divmod(pair2, last)), (i,j,r,s))
                    codes.add(code)
                self.assertEqual(codes, set(range(first*second*third*last)))
            # Ending strictly before the boundary loses the last step.
            self.assertEqual(len(steps(t-b)), k)
            self.assertEqual(sum(F(i+1, g) < t-b for i in range(g)), k-1)

    def test_four_windows_share_a_denominator(self):
        from math import prod
        for m in [*range(1, 23), 64, 65**6]:
            T, S = F(m, 2*(1+m)), F(1, 2*(1+m))
            q, a, t, b = 2*T, 4*T/3, 2*S, 4*S/3
            def raw(x):
                first = x/(3-6*x)*2
                second = 2*x/(3-4*x)
                self.assertEqual(first-second, first*second)
                return first-second
            Z = raw(T)*raw(S)
            N = prod(1/(1-x) for x in [q,a,t,b])
            for k in (1, 2, 3, 7, 43):
                g = 3*(1+m)*k
                W = g**4
                D = prod((1-x)*g for x in (q,a,t,b))
                J = ((q-a)*g)**2 * ((t-b)*g)**2
                self.assertEqual(D, 9*m*(m+3)*(3*m+1)*k**4)
                self.assertEqual(J, m*m*k**4)
                self.assertEqual(D*N, W)
                self.assertEqual(D*Z, J)
                self.assertNotEqual((D+1)*N, W)
                self.assertNotEqual((D+1)*Z, J)
                if k > 1:
                    self.assertNotEqual(W, (3*(1+m))**4)
                    self.assertNotEqual(J, m*m)
            if m == 1:
                self.assertEqual((N,Z), (9, F(1,144)))
            if m == 64:
                self.assertEqual((N,Z), (F(160655625,827584), F(64,116379)))

    def test_normalized_entropy_cold_endpoint(self):
        def band(p):
            T = p/(2*(1+p))
            a, b = 2*T, 4*T/3
            q = b/(1-b)
            A = p+q
            return T, A+a+b, 2*A
        self.assertEqual(band(F(0)), (0,0,0))
        for d in [F(1,10**50), F(1,773), F(4,7), F(1), F(9,2), F(10**15)]:
            T, _, _ = band(d/4)
            self.assertEqual(T, d/(8+2*d))
            self.assertTrue(0 < T < d)
            for j in (1, 2, 10, 931):
                p = d/(4*j)
                S, l, u = band(p)
                self.assertTrue(0 < S <= T)
                self.assertTrue(S < p < l <= u < d)
                self.assertLess(u, 4*p)
                # Weakening a band can keep its outer endpoint large.
                self.assertTrue(l < d < u+d)
        for g in (1,2,3,11,107,10**15):
            for m in (4*g+1, (4*g+1)**6):
                p = F(1,m)
                T, l, u = band(p)
                self.assertTrue(0 < T < p < l <= u < F(1,g))


    def test_raw_chord_intervals(self):
        def pair(T):
            p = 2*T/(1-2*T)
            q = 4*T/(3-4*T)
            A = p+q
            U = (2*A+q)/4
            self.assertEqual(U, T*(2+A))
            return p, q, A, U

        def chord(S, T):
            i, j, B, V = pair(S)
            p, q, A, U = pair(T)
            # The restored measurements use the two radius quotients.
            x, y = p/i, q/j
            lo = A-B+(1-1/x)+(1-1/y)
            hi = A-B+(x-1)+(y-1)
            self.assertTrue(0 < lo < hi)
            J = U-V
            self.assertEqual((T*lo, S*hi), (J, J))
            for t in (F(0), F(1,11), F(1,2), F(1)):
                z = lo+t*(hi-lo)
                self.assertTrue(S <= J/z <= T)
                self.assertTrue(lo <= J/(S+t*(T-S)) <= hi)
            # A different factorization and a widened interval also overlap.
            for a, b in [(A-B+1-1/(x*y), A-B+x*y-1), (lo-J, hi+J)]:
                self.assertTrue(a <= hi and lo <= b)
                self.assertTrue(S*a <= J <= T*b)
            return lo, hi, J

        for T in [F(1,10**45), F(1,4), F(1,3), F(1,2)-F(1,10**45)]:
            for f in (F(1,2), F(1,901), F(1,10**45)):
                a, b = T*(1-f), T+f
                S = (a+T)/2
                R = (min(b,F(1,2))+T)/2
                lo, hi, J = chord(S, T)
                self.assertTrue(a*hi < J <= T*hi)
                lo, hi, J = chord(T, R)
                self.assertTrue(T*lo <= J < b*lo)
        self.assertEqual(chord(F(1,4), F(1,3)), (F(87,40), F(29,10), F(29,40)))

    def test_spreads_fix_the_conserved_combination(self):
        def report(m):
            m = F(m)
            p = 1/m
            h = 1+m
            R = h*h
            u, v = h/R, (R-h)/R
            self.assertEqual((u*m, v*p), (v, u))
            q, j = 2*m/(3+m), 2*p/(3+p)
            D, C = (2*m+3*q)/4, (2*p+3*j)/4
            G = (1+q)*(1+j)
            E = u*D+v*C
            self.assertEqual(2*E+G, 4)
            Z = (m*q/6)*(p*j/6)
            self.assertEqual(E-F(1,2), 54*Z)
            self.assertEqual(E-F(1,2), 6/(3*h*(1+p)+4))
            self.assertTrue(0 < E-F(1,2) < 2/m)
            for k in (1, 2, 7, 43):
                B = (3*k)*((m+3)*k)*(3*m*k)*((3*m+1)*k)
                J = (m*k)**2 * k**2
                self.assertEqual(B*(2*E-1), 108*J)
            for a in (u, v, F(1,2), F(-5), F(0), F(2)):
                b = 1-a
                self.assertEqual(a*R == h, (a,b) == (u,v))
                self.assertEqual(a*m+b*p == 1, m == p or (a,b) == (u,v))
                if a*m+b*p == 1:
                    self.assertEqual(a*D+b*C, E)
            if m > 1:
                self.assertNotEqual(2*(v*D+u*C)+G, 4)
            return D+C, E, G

        self.assertEqual(report(1), (F(7,4), F(7,8), F(9,4)))
        for m, n in [(1,2), (1,64), (64,65), (64,65**6), (10**32,10**32+1)]:
            V, E, G = report(m)
            W, I, H = report(n)
            self.assertTrue(V < W and E > I and G < H)
            self.assertEqual((H-G)/(E-I), 2)
            for k in (F(-2), F(1), F(2), F(2)+F(1,10**45)):
                self.assertEqual(k*E+G == k*I+H, k == 2)


    def test_scalar_diagonal_readings(self):
        def read(a):
            m = (1+a)**6
            p = 1/m
            T, S = m/(2*(1+m)), p/(2*(1+p))
            q, j = 2*m/(3+m), 2*p/(3+p)
            D, C = (2*m+3*q)/4, (2*p+3*j)/4
            E = 2*S*D+2*T*C
            gap = E-F(1,2)
            P = 4*T*S
            scale = 3*(m+p+2)+4
            self.assertTrue(m >= 1 and m > a and m < scale)
            self.assertTrue(0 < S <= T < F(1,2))
            self.assertEqual(T+S, F(1,2))
            self.assertEqual(2*E + (1+q)*(1+j), 4)
            self.assertEqual((3+4*P)*gap, 6*P)
            self.assertEqual(scale*gap, 6)
            for gain in [F(1,19), F(1), m/7, scale/6, scale/6+1]:
                self.assertEqual(gain*gap < 1, 6*gain < scale)
            lower, upper = p+j+2*S+4*S/3, 2*(p+j)
            self.assertTrue(S < p < lower <= upper < 4*p)
            return m, T, S, gap, upper

        for a in [F(0), F(1,101), F(1,2), F(4,7), F(17,5), F(659,7)]:
            m, T, S, gap, upper = read(a)
            n, hot, cold, smaller, tail = read(m)
            self.assertTrue(m+1 <= n and T < hot and cold < S)
            self.assertTrue(0 < smaller < gap and 0 < tail < upper)
            if a:
                gain = a/7
                self.assertTrue(gain*gap < 1 and gain*upper < 1)
        # Resolving one energy test need not resolve the same entropy
        # test with that exact reading. The theorem obtains a new witness.
        _, _, _, gap, upper = read(F(0))
        self.assertTrue(gap < 1 < upper)

    def test_gap_from_temperatures_and_windows(self):
        for m in [1, 2, 17, 64, 65**6, 10**24+7]:
            p = F(1,m)
            T, S = F(m, 2*(m+1)), F(1, 2*(m+1))
            D = (2*m+F(6*m,m+3))/4
            C = (2*p+6*p/(3+p))/4
            E = 2*S*D+2*T*C
            P = (2*T)*(2*S)
            gap = E-F(1,2)
            scale = 3*(1+m)*(1+p)+4
            self.assertEqual(2*T+2*S, 1)
            self.assertEqual((1+m)*(1+p)*P, 1)
            self.assertEqual((3+4*P)*gap, 6*P)
            self.assertTrue(0 < 2*S <= 2*T < 1)
            self.assertEqual(scale*gap, 6)
            self.assertTrue(m < scale < 3*(1+m)**2+5)
            for multiplier in [1, 2, 3, 11]:
                width = 3*(1+m)*multiplier
                cuts = (2*T, 4*T/3, 2*S, 4*S/3)
                ranges = [width*(1-q) for q in cuts]
                denom = ranges[0]*ranges[1]*ranges[2]*ranges[3]
                window = (width*(cuts[0]-cuts[1]))**2 * (width*(cuts[2]-cuts[3]))**2
                self.assertTrue(denom > 0 and window > 0)
                for trial in (E, E+F(1,10**45), F(1,2), D+C, F(-2)):
                    self.assertEqual(2*denom*trial == denom+108*window, trial == E)
                    self.assertEqual((3+4*P)*(trial-F(1,2)) == 6*P, trial == E)
            for a in (F(1), F(10**9), (scale-1)/6, scale/6, (scale+1)/6):
                self.assertEqual(a*gap < 1, 6*a < scale)
            self.assertEqual((scale/6)*gap, 1)

    def test_zero_gap_polynomial_endpoints(self):
        for t in (F(-1), F(0), F(1,10**32), F(1,2), F(1)-F(1,10**32), F(1), F(8)):
            u = 1-t
            P = t*u
            self.assertEqual((3+4*P)*0 == 6*P, (t,u) in ((0,1),(1,0)))
            self.assertEqual(u <= t and (3+4*P)*0 == 6*P, (t,u) == (1,0))
        # The complementary sum is essential to get the unit on the other side.
        self.assertEqual(6*0*F(3,7), 0)
        self.assertNotEqual(F(0)+F(3,7), 1)

    def test_gap_contraction_and_joint_precision(self):
        def gap(m):
            return 6/(3*(1+m)*(1+F(1,m))+4)
        for m in (1, 2, 64, 65**6):
            for a in (1, 2, 9, 10**15):
                stage = a*(3*(1+m)**2+5)
                self.assertLess(m, stage)
                # The argument only uses that any later peak is at least its index.
                for peak in (stage, stage+1, (stage+1)**6):
                    self.assertTrue(0 < a*gap(peak) < gap(m))
        for a in (F(1,6), F(1), F(17,3), F(10**18)):
            for m in (6*a, 6*a+1, (6*a+1)**6):
                p = 1/m
                S = p/(2*(1+p))
                A = p+2*p/(3+p)
                lower, upper = A+2*S+4*S/3, 2*A
                self.assertTrue(0 < a*gap(m) < 1)
                self.assertTrue(0 < S < p < lower <= upper)
                self.assertLess(a*upper, 1)
        self.assertGreater(3*gap(1), 1)
        self.assertGreater(2*(F(1)+F(1,2)), 1)


class AuditChecks(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        raw = gzip.decompress((audit.SAVED / "kernel.json.gz").read_bytes())
        audit.inventory(raw)
        rows, records, *_ = json.loads(raw)
        cls.data = {r[0]: r for r in rows}
        cls.args = {r[0]: r[1] for r in records}

    def test_direct_observables(self):
        def direct(name):
            return {n.split(".")[-1] for n in self.data[audit.NS + name][3]}
        self.assertEqual(direct("ResponseShell"), {
            "And", "Exists", "false", "IntrinsicSum", "ap_value", "rball", "CurvatureTensor"})
        common = {"And", "Exists", "am_mul", "ro_less", "ro_positive", "rpow_at", "ResponseShell"}
        self.assertEqual(direct("AmplitudeDecay"), common | {"Amplitude"})
        self.assertEqual(direct("ShellDecay"), common)
        entries = {"And", "Exists", "IntrinsicSum", "am_mul"}
        self.assertEqual(direct("ShellOrders"), entries)
        self.assertEqual(direct("StepBalance"), entries)
        self.assertEqual(direct("WidthUnits"), {"SameRow", "IntrinsicSum", "rpow_at"})
        self.assertEqual(direct("WidthLoss"), {"And", "Exists", "WidthUnits", "IntrinsicSum"})
        self.assertEqual(direct("RadialLe"), {"Exists", "And", "IntrinsicSum", "ro_real_square"})
        self.assertEqual(direct("RadialCell"), {
            "Exists", "And", "hs_pair", "hs_read", "true", "ap_value"})
        self.assertEqual(direct("RadialBand"), {"RadialCell", "RadialLe", "am_mul", "IntrinsicSum"})
        self.assertEqual(direct("EntropyBand"), {"And", "Exists", "RadialBand", "IntrinsicSum"})
        self.assertEqual(direct("ModeGeometry"), entries | {
            "ShellRow", "ap_value", "hs_read", "true"})
        self.assertEqual(direct("ModeReading"), entries | {
            "WidthUnits", "WidthLoss", "WeightedStep", "WidthMatch"})
        self.assertEqual(direct("EndpointTrial"), entries)
        self.assertEqual(direct("ShiftFit"), entries)
        self.assertEqual(direct("ChannelPair"), entries)
        self.assertEqual(direct("WidthMatch"), entries)
        self.assertEqual(direct("WidthExchange"), entries)
        self.assertEqual(direct("ShellWeight"), entries | {"ShellRow", "StepLoss"})
        self.assertEqual(direct("StepLoss"), entries)
        self.assertEqual(direct("ShellGap"), entries | {"rpow_at"})
        self.assertEqual(direct("ShellAccuracy"), {
            "And", "Exists", "IntrinsicSum", "am_mul", "rc_count", "ro_less", "ShellSum"})
        self.assertEqual(direct("ShellSum"), {"SameRow", "IntrinsicSum", "am_mul", "rpow_at"})
        self.assertEqual(direct("ShellRow"), {
            "And", "Exists", "true", "am_mul", "hs_pair", "hs_read", "ResponseShell"})
        self.assertEqual(direct("WeightedStep"), {
            "And", "Exists", "true", "am_mul", "hs_read", "rpow_at", "Amplitude", "ShellRow"})
        self.assertEqual(direct("ColdVanishes"), {
            "Amplitude", "And", "Exists", "Not", "SameRow", "am_mul", "rc_count", "ro_less", "rpow_at"})

    def test_no_estimates_in_direct_argument(self):
        audit.exact_boundary(self.data)
        for extra in ["ShellSum", "AmplitudeDecay", "StepBalance", "thermal_convergence",
                      "thermal_temperature", "thermal_power_cool", "thermal_comparison"]:
            copy = {**self.data, audit.EXACT: list(self.data[audit.EXACT])}
            copy[audit.EXACT][3] = [*copy[audit.EXACT][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, "direct metric comparison"):
                audit.exact_boundary(copy)

    def test_width_match_needs_no_earlier_balance(self):
        audit.accumulation_boundary(self.data)
        self.assertEqual(self.args[audit.UNIT_MODEL], [])
        self.assertEqual(self.args[audit.ACCUM], self.args[audit.ENTRY])
        for extra in ["StepBalance", "thermal_comparison", "thermal_temperature", "ShellSum",
                      "thermal_exact", "thermal_bounds", "thermal_convergence", "AmplitudeDecay"]:
            copy = {**self.data, audit.ACCUM: list(self.data[audit.ACCUM])}
            copy[audit.ACCUM][3] = [*copy[audit.ACCUM][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, "unit width argument"):
                audit.accumulation_boundary(copy)

    def test_radial_weight_proof_boundary(self):
        audit.weight_boundary(self.data)
        self.assertEqual(self.args[audit.WEIGHT_MODEL], [])
        self.assertEqual(self.args[audit.WEIGHTS], self.args[audit.ENTRY])
        for extra in ["ShellSum", "thermal_return", "thermal_bounds", "thermal_accumulation",
                      "StepBalance", "AmplitudeDecay", "thermal_convergence", "thermal_temperature"]:
            copy = {**self.data, audit.WEIGHTS: list(self.data[audit.WEIGHTS])}
            copy[audit.WEIGHTS][3] = [*copy[audit.WEIGHTS][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, "radial weight derivation"):
                audit.weight_boundary(copy)

    def test_repetition_uses_the_measured_modes(self):
        audit.repetition_boundary(self.data)
        self.assertEqual(self.args[audit.REPETITION_MODEL], [])
        self.assertEqual(self.args[audit.REPETITION], self.args[audit.ENTRY])
        for extra in ["StepBalance", "ShellSum", "thermal_return", "thermal_bounds",
                      "thermal_weights", "thermal_accumulation", "AmplitudeDecay"]:
            copy = {**self.data, audit.REPETITION: list(self.data[audit.REPETITION])}
            copy[audit.REPETITION][3] = [*copy[audit.REPETITION][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, "repeated count derivation"):
                audit.repetition_boundary(copy)
        for source, extra, msg in [
            ("thermal_shift_reading", "thermal_fit_unique", "independently of fitting"),
            ("thermal_shift_reading", "thermal_fit_calibrated", "independently of fitting"),
            ("thermal_secant", "ShiftFit", "signed change"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.repetition_boundary(copy)

    def test_mode_geometry_dependency_boundary(self):
        audit.geometry_boundary(self.data)
        self.assertEqual(self.args[audit.GEOMETRY_MODEL], [])
        self.assertEqual(self.args[audit.GEOMETRY], self.args[audit.ENTRY])
        for extra in ["thermal_repetition", "thermal_weights", "thermal_temperature",
                      "ShellSum", "StepBalance", "thermal_convergence", "ColdVanishes"]:
            copy = {**self.data, audit.GEOMETRY: list(self.data[audit.GEOMETRY])}
            copy[audit.GEOMETRY][3] = [*copy[audit.GEOMETRY][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, "mode geometry derivation"):
                audit.geometry_boundary(copy)
        for source, extra, msg in [
            ("thermal_variation", "ChannelPair", "independently of the count response"),
            ("thermal_variation", "thermal_secant", "independently of the count response"),
            ("thermal_normal_shift", "thermal_normal_unique", "precede calibration"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.geometry_boundary(copy)

    def test_logarithm_dependency_boundary(self):
        audit.logarithm_boundary(self.data)
        self.assertEqual(self.args[audit.LOG_MODEL], [])
        self.assertEqual(self.args[audit.LOGARITHM], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_logarithm", "thermal_temperature", "logarithmic interval derivation"),
            ("thermal_logarithm", "StepBalance", "logarithmic interval derivation"),
            ("thermal_band_cut", "thermal_refine", "precede precision"),
            ("thermal_band_overlap", "ModeGeometry", "precede precision"),
            ("thermal_precision", "thermal_count_ceiling", "measured square root"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.logarithm_boundary(copy)

    def test_energy_dependency_boundary(self):
        audit.energy_boundary(self.data)
        self.assertEqual(self.args[audit.ENERGY_MODEL], [])
        self.assertEqual(self.args[audit.ENERGY], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_energy_laws", "thermal_temperature", "finite energy derivation"),
            ("thermal_energy_laws", "thermal_logarithm", "finite energy derivation"),
            ("thermal_joint_endpoints", "thermal_count_ceiling", "before count precision"),
            ("thermal_joint_endpoints", "thermal_refine", "before count precision"),
            ("thermal_trial_family", "RadialCell", "before calibration"),
            ("thermal_entropy_apart", "thermal_mode_record", "actual product cut"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.energy_boundary(copy)

    def test_order_dependency_boundary(self):
        audit.order_boundary(self.data)
        self.assertEqual(self.args[audit.ORDER_MODEL], [])
        self.assertEqual(self.args[audit.ORDER], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("RetainedObservation", "thermal_order_iff", "without ordering"),
            ("thermal_contact_precedence", "EntropyBand", "before thermal fitting"),
            ("thermal_cross_order", "RetentionAfter", "signed crossing"),
            ("thermal_observation_order", "thermal_cross_order", "thermal order"),
            ("thermal_order_return", "polar_closed", "locked return"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.order_boundary(copy)
        for source, missing, msg in [
            ("thermal_contact_precedence", "thermal_contact_order", "before thermal fitting"),
            ("thermal_cross_order", "thermal_cross_positive", "signed crossing"),
            ("thermal_observation_read", "thermal_coupled_band", "derive their intervals"),
            ("thermal_observation_order", "thermal_observation_tie", "thermal order"),
            ("thermal_order_comparison", "thermal_contact_precedence", "independent order"),
            ("thermal_order_return", "thermal_observation_exists", "locked return"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + missing, self.data[key][3])
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.order_boundary(copy)

    def test_cell_dependency_boundary(self):
        audit.cell_boundary(self.data)
        self.assertEqual(self.args[audit.CELL_MODEL], [])
        self.assertEqual(self.args[audit.CELL], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("LabelMate", "Origin", "without retaining"),
            ("CellOutputs", "RetainedRows", "without retaining"),
            ("OutputAfter", "RetentionAfter", "without retaining"),
            ("thermal_mate_raw", "RetentionAfter", "before observing"),
            ("thermal_mate_unique", "RadiusPeak", "before observing"),
            ("thermal_output_frame", "RetainedRows", "transverse cell"),
            ("thermal_output_peak", "thermal_retained_peak", "earlier retention"),
            ("thermal_output_sheet", "SingleBlank", "two histories"),
            ("thermal_cell_return", "polar_closed", "locked input"),
        ]:
            key = audit.NS + source
            target = next(n for n in self.data if n.split(".")[-1] == extra)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], target]
            with self.assertRaisesRegex(ValueError, msg):
                audit.cell_boundary(copy)
        for source, missing, msg in [
            ("thermal_mate_unique", "thermal_mate_forced", "before observing"),
            ("thermal_output_seed", "thermal_output_frame", "transverse cell"),
            ("thermal_output_new_test", "thermal_output_maximum", "earlier retention"),
            ("thermal_output_history", "thermal_initial_sheet", "two histories"),
            ("thermal_output_observed", "thermal_single_without_empty", "actual output"),
            ("thermal_cell_return", "thermal_mate_raw", "locked input"),
        ]:
            self.check_removed_dependency(audit.cell_boundary, source, missing, msg)

    def check_removed_dependency(self, check, source, missing, msg, namespace=audit.NS):
        key = audit.NS + source
        self.assertIn(namespace + missing, self.data[key][3])
        copy = {**self.data, key: list(self.data[key])}
        copy[key][3] = [n for n in copy[key][3] if n != namespace + missing]
        with self.assertRaisesRegex(ValueError, msg):
            check(copy)

    def test_partition_dependency_boundary(self):
        audit.partition_boundary(self.data)
        self.assertEqual(self.args[audit.PARTITION_MODEL], [])
        self.assertEqual(self.args[audit.PARTITION], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_partition_sample", "thermal_joint_endpoints", "measured total"),
            ("thermal_partition_product", "ShellTotal", "two geometries"),
            ("thermal_partition_secant", "thermal_variation", "heat capacity"),
            ("thermal_partition_capacity", "thermal_partition_width", "heat capacity"),
            ("thermal_partition_return", "polar_closed", "locked input"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.partition_boundary(copy)
        for source, missing, msg in [
            ("thermal_partition_sample", "thermal_mass_radii", "measured total"),
            ("thermal_partition_sample", "thermal_cut_finite", "measured total"),
            ("thermal_partition_product", "thermal_geometry_read", "two geometries"),
            ("thermal_partition_capacity", "thermal_variation", "heat capacity"),
            ("thermal_partition_joint", "thermal_partition_quotient", "one quotient"),
            ("thermal_partition_joint", "thermal_partition_width", "one quotient"),
            ("thermal_partition_return", "thermal_partition_joint", "locked input"),
        ]:
            self.check_removed_dependency(audit.partition_boundary, source, missing, msg)

    def test_paired_dependency_boundary(self):
        audit.paired_boundary(self.data)
        self.assertEqual(self.args[audit.PAIRED_MODEL], [])
        self.assertEqual(self.args[audit.PAIRED], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("PairedAfter", "CellOutputs", "Iterate just"),
            ("PairedAfter", "Origin", "Iterate just"),
            ("thermal_pair_blank", "RetainedRows", "compact cell"),
            ("thermal_pair_unit", "thermal_contact_cell", "compact cell"),
            ("thermal_pair_keep", "RetentionAfter", "gain a new one"),
            ("thermal_paired_return", "polar_closed", "locked input"),
        ]:
            key = audit.NS + source
            target = next(n for n in self.data if n.split(".")[-1] == extra)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], target]
            with self.assertRaisesRegex(ValueError, msg):
                audit.paired_boundary(copy)
        for source, missing, msg in [
            ("thermal_pair_inputs", "thermal_pair_shift", "inverse shifts"),
            ("thermal_pair_shells", "thermal_pair_window", "inverse shifts"),
            ("thermal_pair_blank", "thermal_pair_interpolate", "compact cell"),
            ("thermal_pair_new_test", "thermal_pair_keep", "gain a new one"),
            ("thermal_pair_least", "thermal_pair_blank", "least collection"),
            ("thermal_pair_union", "thermal_pair_history", "least collection"),
            ("thermal_pair_observed", "thermal_single_without_empty", "least collection"),
            ("thermal_paired_return", "thermal_pair_after", "locked input"),
        ]:
            self.check_removed_dependency(audit.paired_boundary, source, missing, msg)

    def test_energy_precision_dependency_boundary(self):
        audit.precision_boundary(self.data)
        self.assertEqual(self.args[audit.PRECISION_MODEL], [])
        self.assertEqual(self.args[audit.PRECISION], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_energy_deficit", "RetainedObservation", "directly on a shell"),
            ("thermal_observation_energy", "thermal_cold_cofinal", "actual count"),
            ("thermal_energy_precision", "polar_closed", "limit premise"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.precision_boundary(copy)
        for source, missing, msg in [
            ("thermal_energy_deficit", "thermal_cut_finite", "directly on a shell"),
            ("thermal_observation_energy", "thermal_retained_count", "actual count"),
            ("thermal_energy_precision", "thermal_observation_exists", "limit premise"),
        ]:
            self.check_removed_dependency(audit.precision_boundary, source, missing, msg)

    def test_contact_gain_dependency_boundary(self):
        audit.gains_boundary(self.data)
        self.assertEqual(self.args[audit.GAINS_MODEL], [])
        self.assertEqual(self.args[audit.GAINS], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("ContactEnergyAt", "ColdVanishes", "Read the energy"),
            ("thermal_energy_stage", "thermal_cold_cofinal", "both sides"),
            ("thermal_energy_gain", "thermal_energy_precision", "single successful"),
            ("thermal_gains_return", "polar_closed", "selected solution"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.gains_boundary(copy)
        for source, missing, msg in [
            ("thermal_energy_stage", "thermal_contact_energy_same", "both sides"),
            ("thermal_energy_threshold", "thermal_add_lt", "single successful"),
            ("thermal_gains_return", "thermal_energy_gain", "selected solution"),
        ]:
            self.check_removed_dependency(audit.gains_boundary, source, missing, msg)

    def test_period_dependency_boundary(self):
        audit.period_boundary(self.data)
        self.assertEqual(self.args[audit.PERIOD_MODEL], [])
        self.assertEqual(self.args[audit.PERIOD], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("PairPass", "RetainedRows", "definition of passage"),
            ("PairPass", "InsideRadii", "definition of passage"),
            ("thermal_pass_period", "thermal_retention_period", "Exclude cycles"),
            ("thermal_compact_again", "RadiusPeak", "Exclude cycles"),
            ("thermal_inside_count", "thermal_cold_cofinal", "Exclude cycles"),
            ("thermal_pass_unique", "ContactEnergyAt", "greatest return"),
            ("thermal_period_return", "polar_closed", "original binders"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.period_boundary(copy)
        for source, missing, msg in [
            ("thermal_partner_transport", "thermal_partner_cover", "Realize the partner"),
            ("thermal_trace_output", "thermal_trace_shift", "Realize the partner"),
            ("thermal_compact_again", "thermal_turn_root", "both trace cases"),
            ("thermal_compact_again", "thermal_turn_large", "both trace cases"),
            ("thermal_compact_again", "thermal_turn_small", "both trace cases"),
            ("thermal_inside_emit", "thermal_inside_count", "Exclude cycles"),
            ("thermal_pass_period", "thermal_pass_compare", "Exclude cycles"),
            ("thermal_pass_greatest", "thermal_large_supply", "greatest return"),
            ("thermal_pass_unique", "thermal_retention_cofinal", "greatest return"),
            ("thermal_pass_cold", "thermal_pass_past", "predecessor families"),
            ("thermal_period_return", "thermal_energy_gain", "original binders"),
        ]:
            self.check_removed_dependency(audit.period_boundary, source, missing, msg)

    def test_return_boundary(self):
        audit.return_boundary(self.data)
        self.assertEqual(self.args[audit.RETURN_SELECTION_MODEL], [])
        self.assertEqual(self.args[audit.RETURN_SELECTION], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("DiagonalEnergy", "RadiusPeak", "local energy"),
            ("ResolvesEnergy", "InsideRadii", "local energy"),
            ("thermal_return_local", "WeightedEnergy", "local energy"),
            ("thermal_return_move", "thermal_pass_period", "arbitrary positive passage"),
            ("thermal_return_greatest", "thermal_retention_cofinal", "full energy precision"),
            ("thermal_return_selection", "polar_closed", "original datum"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.return_boundary(copy)
        for source, missing, msg in [
            ("thermal_return_local", "thermal_return_gap", "local energy"),
            ("thermal_return_balance", "thermal_spread_balance", "local energy"),
            ("thermal_return_move", "thermal_return_advance", "arbitrary positive passage"),
            ("thermal_return_test", "thermal_return_joint", "full energy precision"),
            ("thermal_return_order", "thermal_return_detect", "full energy precision"),
            ("thermal_return_greatest", "thermal_pass_greatest", "full energy precision"),
            ("thermal_return_no_restart", "thermal_return_no_nearest", "actual finite readings"),
            ("thermal_return_finite", "thermal_return_stage", "actual finite readings"),
            ("thermal_return_selection", "thermal_pass_unique", "original datum"),
            ("thermal_return_model", "thermal_return_selection", "original datum"),
        ]:
            self.check_removed_dependency(audit.return_boundary, source, missing, msg)

    def test_excess_boundary(self):
        audit.excess_boundary(self.data)
        self.assertEqual(self.args[audit.EXCESS_MODEL], [])
        self.assertEqual(self.args[audit.EXCESS], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("WeightedEnergy", "thermal_excess_identity", "measured energy"),
            ("EnergyLower", "thermal_excess_gain", "measured energy"),
            ("thermal_excess_core", "thermal_excess_count", "measured product"),
            ("thermal_excess_count", "WeightedEnergy", "finite counts"),
            ("thermal_excess_endpoint", "CoupledModes", "formal endpoints"),
            ("thermal_excess_temperature", "thermal_excess_endpoint", "formal endpoints"),
            ("thermal_excess_tail", "thermal_cold_entropy_iff", "scalar precision"),
            ("thermal_excess_return", "polar_closed", "original datum"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.excess_boundary(copy)
        for source, missing, msg in [
            ("thermal_excess_core", "thermal_mass_at", "measured product"),
            ("thermal_excess_core", "thermal_mode_maximum", "measured product"),
            ("thermal_excess_grid", "thermal_window_joint", "finite counts"),
            ("thermal_excess_grid", "thermal_excess_count", "finite counts"),
            ("thermal_excess_temperature", "thermal_geometry_read", "formal endpoints"),
            ("thermal_excess_endpoint", "am_zero", "formal endpoints"),
            ("thermal_excess_order", "thermal_spread_balance", "formal endpoints"),
            ("thermal_excess_oriented", "thermal_excess_endpoint", "formal endpoints"),
            ("thermal_excess_witness", "thermal_excess_scale", "scalar precision"),
            ("thermal_excess_tail", "thermal_cold_read", "scalar precision"),
            ("thermal_excess_lower", "thermal_excess_tail", "scalar precision"),
            ("thermal_excess_precision", "thermal_cold_entropy_iff", "scalar precision"),
            ("thermal_excess_model", "thermal_excess_return", "original datum"),
        ]:
            self.check_removed_dependency(audit.excess_boundary, source, missing, msg,
                                          audit.JOINT if missing == "am_zero" else audit.NS)

    def test_law_boundary(self):
        audit.law_boundary(self.data)
        for theorem, model in ((audit.TANGENT, audit.TANGENT_MODEL), (audit.SPREAD, audit.SPREAD_MODEL)):
            self.assertEqual(self.args[model], [])
            self.assertEqual(self.args[theorem], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("RawChord", "ModeGeometry", "raw chord"),
            ("EntropyTangent", "thermal_chord_read", "raw chord"),
            ("thermal_tangent_iff", "thermal_partition_sample", "scalar precision"),
            ("SpreadReport", "SpreadMix", "prescribe balance"),
            ("SpreadMix", "ro_positive", "prescribe balance"),
            ("thermal_spread_census", "thermal_spread_balance", "weight comparisons"),
            ("thermal_spread_transfer", "SpreadReport", "coefficient selection"),
            ("thermal_spread_return", "polar_closed", "locked input"),
        ]:
            key = audit.NS + source
            extra_key = next(k for k in self.data if k.split(".")[-1] == extra)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], extra_key]
            with self.assertRaisesRegex(ValueError, msg):
                audit.law_boundary(copy)
        for source, missing, msg in [
            ("thermal_chord_read", "thermal_chord_overlap", "raw radius"),
            ("thermal_chord_energy", "thermal_mode_raw_identity", "raw radius"),
            ("thermal_ratio_range", "thermal_scalar_modes", "scalar precision"),
            ("thermal_tangent_iff", "thermal_ratio_interior", "scalar precision"),
            ("thermal_tangent_return", "thermal_partition_sample", "scalar precision"),
            ("thermal_spread_fixed", "thermal_spread_rows", "weight comparisons"),
            ("thermal_spread_census", "thermal_census_shape", "weight comparisons"),
            ("thermal_spread_balance", "thermal_pair_channels", "coefficient selection"),
            ("thermal_spread_change", "thermal_spread_transfer", "coefficient selection"),
            ("thermal_tangent_model", "thermal_tangent_return", "locked input"),
            ("thermal_spread_model", "thermal_spread_return", "locked input"),
        ]:
            self.check_removed_dependency(audit.law_boundary, source, missing, msg)

    def test_window_boundary(self):
        audit.window_boundary(self.data)
        for theorem, model in [(audit.WINDOW, audit.WINDOW_MODEL), (audit.COLD_LAW, audit.COLD_LAW_MODEL)]:
            self.assertEqual(self.args[model], [])
            self.assertEqual(self.args[theorem], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("WindowBox", "ModeReading", "measured steps"),
            ("WindowRank", "ProjectionCensus", "measured steps"),
            ("thermal_window_channel", "ModeGeometry", "calibration"),
            ("thermal_window_return", "thermal_mass_identity", "previous conversion"),
            ("thermal_cold_control", "thermal_contact_fit", "scalar modes"),
            ("ContactModes", "EntropyBand", "contact positivity"),
            ("thermal_cold_entropy_iff", "thermal_contact_precision", "contact positivity"),
            ("thermal_cold_law", "polar_closed", "original datum"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.window_boundary(copy)
        for source, missing, msg in [
            ("thermal_rectangle", "thermal_index_same", "rectangular ranges"),
            ("thermal_window_fit", "thermal_mass_radii", "calibration"),
            ("thermal_window_at", "thermal_mass_family", "previous conversion"),
            ("thermal_window_return", "thermal_window_realize", "previous conversion"),
            ("thermal_cold_endpoint", "thermal_entropy_overlap", "scalar modes"),
            ("thermal_cold_control", "thermal_scalar_modes", "scalar modes"),
            ("thermal_cold_tail", "thermal_cold_read", "contact positivity"),
            ("thermal_cold_entropy_iff", "thermal_cold_tail", "contact positivity"),
            ("thermal_cold_law_model", "thermal_cold_law", "original datum"),
        ]:
            self.check_removed_dependency(audit.window_boundary, source, missing, msg)

    def test_resolution_boundary(self):
        audit.resolution_boundary(self.data)
        for theorem, model in ((audit.TALLY, audit.TALLY_MODEL),
                               (audit.RESOLUTION, audit.RESOLUTION_MODEL),
                               (audit.MERGE, audit.MERGE_MODEL), (audit.FOUR, audit.FOUR_MODEL)):
            self.assertEqual(self.args[model], [])
            self.assertEqual(self.args[theorem], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("PartitionTally", "StepLoss", "counted prefix"),
            ("ScaleAnchor", "thermal_census_shifts", "two corrections"),
            ("ScaleCommute", "StepLoss", "two corrections"),
            ("thermal_scale_anchor_unique", "thermal_raw_pair", "two corrections"),
            ("thermal_scale_read_unique", "ProjectionCensus", "two corrections"),
            ("TallyReading", "ShellWeight", "two corrections"),
            ("PartitionRefinement", "UnitPartition", "integer scaling"),
            ("thermal_lift_reach", "thermal_lift_grid", "integer scaling"),
            ("RefinedReading", "PartitionRefinement", "every resolution"),
            ("RefinedReading", "ShellWeight", "every resolution"),
            ("thermal_lift_merge", "RefinedReading", "joint refinement"),
            ("thermal_lift_intersection", "thermal_retained_peak", "joint refinement"),
            ("thermal_merge_return", "polar_closed", "locked input"),
            ("thermal_span_adjacent", "PeakRatio", "gap from measured"),
            ("thermal_four_ranks", "SpanReach", "gap from measured"),
            ("thermal_four_return", "thermal_scale_anchor_at", "two contact cuts"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data.keys())
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.resolution_boundary(copy)
        for source, missing, msg in [
            ("thermal_tally_iff", "thermal_span_grid", "counted prefix"),
            ("thermal_scale_anchor_unique", "thermal_scale_anchor_cancel", "two corrections"),
            ("thermal_scale_commute_unique", "thermal_scale_commute_cancel", "two corrections"),
            ("thermal_scaled_tally", "thermal_census_prefix", "finite calibration"),
            ("thermal_tally_totals", "thermal_scale_totals_unique", "finite calibration"),
            ("thermal_tally_interval", "thermal_weight_iff", "finite calibration"),
            ("thermal_tally_reading", "thermal_scale_anchor_unique", "finite calibration"),
            ("thermal_lift_reach", "thermal_span_rank", "integer scaling"),
            ("thermal_refinement_exists", "thermal_lift_count", "integer scaling"),
            ("thermal_refinement_iff", "thermal_lift_grid", "integer scaling"),
            ("thermal_resolution", "thermal_totals_count", "every resolution"),
            ("thermal_refined_sound", "thermal_scale_read_unique", "every resolution"),
            ("thermal_refined_iff", "thermal_projection_totals", "every resolution"),
            ("thermal_resolved_weight", "thermal_refined_iff", "every resolution"),
            ("thermal_resolution_return", "thermal_resolution_half", "every resolution"),
            ("thermal_lift_intersection", "thermal_lift_coprime", "joint refinement"),
            ("thermal_lift_merge", "thermal_lift_product", "joint refinement"),
            ("thermal_merged_counts", "thermal_resolved_weight", "joint refinement"),
            ("thermal_merged_counts", "thermal_retained_peak", "joint refinement"),
            ("thermal_merge_return", "thermal_retained_count", "joint refinement"),
            ("thermal_span_adjacent", "thermal_span_gap", "gap from measured"),
            ("thermal_four_cells", "thermal_mode_cuts", "gap from measured"),
            ("thermal_four_ranks", "thermal_channel_gap", "gap from measured"),
            ("thermal_four_grid", "thermal_lift_grid", "two contact cuts"),
            ("thermal_four_test", "thermal_span_adjacent", "two contact cuts"),
            ("thermal_four_return", "thermal_coupled_at", "two contact cuts"),
            ("thermal_four_return", "thermal_four_test", "two contact cuts"),
        ]:
            self.check_removed_dependency(audit.resolution_boundary, source, missing, msg)

    def test_span_dependency_boundary(self):
        audit.span_boundary(self.data)
        for theorem, model in ((audit.SPAN, audit.SPAN_MODEL), (audit.REPORTS, audit.REPORTS_MODEL),
                               (audit.DUAL_PARTITION, audit.DUAL_PARTITION_MODEL)):
            self.assertEqual(self.args[model], [])
            self.assertEqual(self.args[theorem], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("OrthogonalRead", "ShellWeight", "two spheres"),
            ("ProjectionSpan", "SpanGrid", "two spheres"),
            ("SpanGrid", "ProjectionCensus", "two spheres"),
            ("UnitPartition", "ProjectionCensus", "two spheres"),
            ("thermal_span_grid", "thermal_unit_floor", "interval width"),
            ("thermal_span_forced", "thermal_span_rank", "arbitrary cover"),
            ("thermal_span_fit", "thermal_span_grid", "fitted ratios"),
            ("thermal_span_return", "polar_closed", "fitted ratios"),
            ("PeakReport", "ShellReports", "full sphere"),
            ("thermal_peak_report", "thermal_census_collision", "full sphere"),
            ("ReportCode", "PeakReport", "full sphere"),
            ("thermal_projection_tags", "PeakRatio", "finite code"),
            ("thermal_peak_grid_code", "thermal_peak_no_tags", "finite code"),
            ("thermal_span_next_cover", "RetentionAfter", "attained peak"),
            ("thermal_span_reports", "polar_closed", "attained peak"),
            ("thermal_span_room", "thermal_span_fit", "two orders"),
            ("thermal_mixed_cut", "UnitPartition", "two orders"),
            ("thermal_span_first", "PeakRatio", "contact sphere"),
            ("thermal_dual_partition", "polar_closed", "contact sphere"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data.keys())
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.span_boundary(copy)
        for source, missing, msg in [
            ("thermal_orthogonal_iff", "ap_formula", "interval width"),
            ("thermal_span_iff", "thermal_orthogonal_iff", "interval width"),
            ("thermal_span_rank", "thermal_span_order", "interval width"),
            ("thermal_span_grid", "thermal_span_scale", "interval width"),
            ("thermal_span_cover", "thermal_unit_floor", "arbitrary cover"),
            ("thermal_cover_unique", "thermal_span_forced", "arbitrary cover"),
            ("thermal_cover_iff", "thermal_cover_advance", "arbitrary cover"),
            ("thermal_span_fit", "thermal_contact_fit", "fitted ratios"),
            ("thermal_span_return", "thermal_cover_iff", "fitted ratios"),
            ("thermal_peak_report", "thermal_projection_transfer", "full sphere"),
            ("thermal_peak_report", "thermal_projection_diagonal", "full sphere"),
            ("thermal_projection_tags", "thermal_divide", "finite code"),
            ("thermal_peak_no_tags", "thermal_projection_tags", "finite code"),
            ("thermal_peak_grid_code", "thermal_projection_count", "finite code"),
            ("thermal_span_next_cover", "thermal_span_return_iff", "attained peak"),
            ("thermal_span_reports", "thermal_retention_radius", "attained peak"),
            ("thermal_span_reports", "thermal_peak_no_tags", "attained peak"),
            ("thermal_span_room", "thermal_span_forced", "two orders"),
            ("thermal_dual_cover", "thermal_equal_cover", "two orders"),
            ("thermal_span_contact", "thermal_span_sphere", "contact sphere"),
            ("thermal_span_first", "thermal_retention_example", "contact sphere"),
            ("thermal_dual_partition", "thermal_span_contact", "contact sphere"),
            ("thermal_dual_partition", "thermal_retained_contact", "contact sphere"),
        ]:
            namespace = audit.JOINT if missing == "ap_formula" else audit.NS
            self.check_removed_dependency(audit.span_boundary, source, missing, msg, namespace)

    def test_census_dependency_boundary(self):
        audit.census_boundary(self.data)
        for theorem, model in ((audit.CENSUS, audit.CENSUS_MODEL),
                               (audit.CENSUS_WEIGHT, audit.CENSUS_WEIGHT_MODEL)):
            self.assertEqual(self.args[model], [])
            self.assertEqual(self.args[theorem], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("ShellProjection", "ro_less", "actual projection"),
            ("ShellReports", "BandCell", "actual projection"),
            ("ProjectionCensus", "ShellWeight", "actual projection"),
            ("thermal_census_shape", "thermal_retained_peak", "index their pairs"),
            ("thermal_census_return", "polar_closed", "cooling"),
            ("thermal_census_cells", "PeakRatio", "partner sphere"),
            ("thermal_entropy_corrects", "ProjectionCensus", "entropy factors"),
            ("thermal_curve_unit", "ShellWeight", "spacing"),
            ("thermal_census_unit", "thermal_curve_unit", "spacing"),
            ("ProjectionTotals", "thermal_census_shape", "cumulative counts"),
            ("thermal_census_endpoint", "RadiusPeak", "cumulative counts"),
            ("thermal_census_weight", "polar_closed", "nonintegral interval"),
        ]:
            key = audit.NS + source
            namespace = audit.JOINT if extra == "ro_less" else audit.NS
            self.assertIn(namespace + extra, self.data.keys())
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], namespace + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.census_boundary(copy)
        for source, missing, msg in [
            ("thermal_projection_iff", "rm_cauchy", "index their pairs"),
            ("thermal_projection_iff", "ap_formula", "index their pairs"),
            ("thermal_projection_grid", "count_remainder", "index their pairs"),
            ("thermal_projection_grid", "thermal_index_same", "index their pairs"),
            ("thermal_census_shape", "thermal_index_cut", "index their pairs"),
            ("thermal_census_cells", "thermal_labels_fixed", "partner sphere"),
            ("thermal_census_cells", "thermal_pair_sphere", "partner sphere"),
            ("thermal_census_collision", "thermal_projection_diagonal", "partner sphere"),
            ("thermal_projection_transfer", "thermal_le_scale", "partner sphere"),
            ("thermal_census_weight", "thermal_entropy_corrects", "entropy factors"),
            ("thermal_census_weight", "thermal_coupled_at", "entropy factors"),
            ("thermal_census_peak", "thermal_contact_fit", "cooling"),
            ("thermal_census_peak", "thermal_retained_peak", "cooling"),
            ("thermal_curve_unit", "thermal_curve_same", "spacing"),
            ("thermal_census_unit", "thermal_census_separate", "spacing"),
            ("thermal_shell_step_counts", "thermal_curve_only", "spacing"),
            ("thermal_census_prefix", "thermal_shell_step_counts", "cumulative counts"),
            ("thermal_census_endpoint", "thermal_projection_totals", "cumulative counts"),
            ("thermal_census_weight", "thermal_census_gap", "nonintegral interval"),
        ]:
            namespace = audit.JOINT if missing in {"rm_cauchy", "ap_formula"} else audit.NS
            self.check_removed_dependency(audit.census_boundary, source, missing, msg, namespace)

    def test_exchange_dependency_boundary(self):
        audit.exchange_boundary(self.data)
        self.assertEqual(self.args[audit.EXCHANGE_MODEL], [])
        self.assertEqual(self.args[audit.EXCHANGE], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_observation_totals", "thermal_partition_joint", "given observation"),
            ("thermal_channel_gain", "RetainedObservation", "Separate one channel"),
            ("thermal_channel_balance", "ShellTotal", "Separate one channel"),
            ("thermal_measured_exchange", "OutputAfter", "order the two"),
            ("thermal_exchange_return", "polar_closed", "cell sequence"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.exchange_boundary(copy)
        for source, missing, msg in [
            ("thermal_observation_totals", "thermal_mass_radii", "given observation"),
            ("thermal_observation_totals", "thermal_cut_finite", "given observation"),
            ("thermal_channel_gain", "thermal_partition_joint", "Separate one channel"),
            ("thermal_measured_exchange", "thermal_ratio_exchange", "common temperature"),
            ("thermal_measured_exchange", "thermal_channel_balance", "common temperature"),
            ("thermal_exchange_return", "thermal_output_observed", "cell sequence"),
        ]:
            self.check_removed_dependency(audit.exchange_boundary, source, missing, msg)

    def test_successor_dependency_boundary(self):
        audit.successor_boundary(self.data)
        self.assertEqual(self.args[audit.SUCCESSOR_MODEL], [])
        self.assertEqual(self.args[audit.SUCCESSOR], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("SingleBlank", "RadiusPeak", "before identifying"),
            ("thermal_frame_split", "RetainedRows", "arbitrary peak"),
            ("thermal_blank_successor", "RetentionAfter", "before counting"),
            ("thermal_predecessor_test", "CoupledModes", "before counting"),
            ("thermal_single_first", "EntropyBand", "before counting"),
            ("thermal_ratio_adjacent", "thermal_entropy_adjacent", "independently of interval"),
            ("thermal_entropy_adjacent", "SingleBlank", "actual intervening"),
            ("thermal_successor_return", "polar_closed", "locked datum"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.successor_boundary(copy)
        for source, missing, msg in [
            ("thermal_no_lower_contact", "thermal_frame_split", "arbitrary peak"),
            ("thermal_blank_successor", "thermal_single_restrict", "both diagonal"),
            ("thermal_previous_unique", "thermal_sixth_increase", "existence and uniqueness"),
            ("thermal_ratio_adjacent", "thermal_single_adjacent", "independently of interval"),
            ("thermal_entropy_adjacent", "thermal_count_room", "actual intervening"),
            ("thermal_successor_return", "thermal_single_first", "locked datum"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + missing, self.data[key][3])
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.successor_boundary(copy)

    def test_feedback_dependency_boundary(self):
        audit.feedback_boundary(self.data)
        self.assertEqual(self.args[audit.FEEDBACK_MODEL], [])
        self.assertEqual(self.args[audit.FEEDBACK], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("CommonLabelReturn", "thermal_contact_one", "directions and links"),
            ("DirectionalEntryReturn", "thermal_contact_one", "directions and links"),
            ("thermal_shared_origin", "polar_select", "single split"),
            ("thermal_direction_origin", "thermal_shared_origin", "different common label"),
            ("thermal_direction_iff", "polar_select", "precede geometry"),
            ("thermal_common_static", "polar_select", "change of row"),
            ("thermal_moving_iff", "thermal_label_readback", "change of row"),
            ("thermal_moving_split", "ReadThrough", "change of row"),
            ("thermal_split_generator", "DirectionalEntryReturn", "directional split"),
            ("thermal_local_split", "ReadThrough", "directional split"),
            ("thermal_outside_entry", "polar_select", "directional split"),
            ("thermal_direction_boundary", "thermal_direction_origin", "proper direction"),
            ("thermal_feedback_skew", "RetentionAfter", "before choosing"),
            ("thermal_label_cycle", "EntropyBand", "peak and nearest"),
            ("thermal_feedback_stages", "thermal_feedback_skew", "crossed contacts"),
            ("thermal_feedback_return", "polar_closed", "separating test"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + extra, self.data)
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.feedback_boundary(copy)
        for source, missing, msg in [
            ("thermal_shared_origin", "thermal_shared_collapse", "single split"),
            ("thermal_direction_origin", "thermal_common_contact", "different common label"),
            ("thermal_direction_iff", "thermal_direction_origin", "precede geometry"),
            ("thermal_common_static", "thermal_direction_origin", "change of row"),
            ("thermal_moving_iff", "thermal_common_static", "change of row"),
            ("thermal_moving_split", "thermal_moving_iff", "change of row"),
            ("thermal_local_split", "thermal_split_generator", "directional split"),
            ("thermal_outside_entry", "thermal_local_split", "directional split"),
            ("thermal_direction_select", "thermal_direction_iff", "first return"),
            ("thermal_feedback_skew", "thermal_skew_center", "before choosing"),
            ("thermal_label_cycle", "thermal_contact_step", "peak and nearest"),
            ("thermal_feedback_stages", "thermal_contact_memory", "crossed contacts"),
            ("thermal_feedback_return", "thermal_direction_select", "separating test"),
        ]:
            key = audit.NS + source
            self.assertIn(audit.NS + missing, self.data[key][3])
            copy = {**self.data, key: list(self.data[key])}
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.feedback_boundary(copy)

    def test_passage_dependency_boundary(self):
        audit.passage_boundary(self.data)
        self.assertEqual(self.args[audit.PASSAGE_MODEL], [])
        self.assertEqual(self.args[audit.PASSAGE], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("SpreadMean", "SingleBlank", "two measured fractions"),
            ("CutMoment", "RetentionAfter", "two measured fractions"),
            ("thermal_cut_at", "RadiusPeak", "specified diagonals"),
            ("thermal_moment_change", "PoolReports", "before choosing a report"),
            ("thermal_mixed_readings", "SingleBlank", "reciprocal identity"),
            ("thermal_observed_family", "RetentionAfter", "all ordered triples"),
            ("thermal_retention_adjacent", "SingleBlank", "without assuming an attained peak"),
            ("thermal_blank_passage", "PoolComparison", "missing single blanks"),
            ("thermal_blank_counts", "SpreadMean", "count before evaluating"),
            ("thermal_contact_cut", "thermal_pool_return", "spread mean on the observed masses"),
            ("thermal_passage_return", "polar_closed", "entire passage"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data.keys())
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.passage_boundary(copy)
        for source, missing, msg in [
            ("thermal_cut_at", "thermal_factor_label", "specified diagonals"),
            ("thermal_mixed_readings", "thermal_mixed_reciprocals", "reciprocal identity"),
            ("thermal_moment_change", "thermal_moment_identifies", "before choosing a report"),
            ("thermal_observed_family", "thermal_cut_at", "all ordered triples"),
            ("thermal_retention_adjacent", "thermal_retention_map", "without assuming an attained peak"),
            ("thermal_blank_passage", "thermal_spread_skipped", "missing single blanks"),
            ("thermal_blank_counts", "thermal_blank_ratios", "count before evaluating"),
            ("thermal_contact_cut", "thermal_blank_passage", "spread mean on the observed masses"),
            ("thermal_passage_return", "thermal_contact_cut", "entire passage"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.passage_boundary(copy)

    def test_pool_dependency_boundary(self):
        audit.pool_boundary(self.data)
        self.assertEqual(self.args[audit.POOL_MODEL], [])
        self.assertEqual(self.args[audit.POOL], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("PoolReports", "RadialBand", "common density"),
            ("MeasuredCut", "PoolReports", "before reporting"),
            ("thermal_adjacent_weights", "PoolGain", "shared amplitude"),
            ("thermal_pool_forced", "MeasuredCut", "independently of entropy"),
            ("thermal_pool_gain", "PoolReports", "measured bisection"),
            ("thermal_pool_comparison", "thermal_adjacent_weights", "common total"),
            ("thermal_pool_return", "polar_closed", "unchanged datum"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data.keys())
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.pool_boundary(copy)
        for source, missing, msg in [
            ("thermal_adjacent_weights", "thermal_interval_family", "shared amplitude"),
            ("thermal_pool_forced", "thermal_pool_fixed", "independently of entropy"),
            ("thermal_pool_gain", "thermal_pool_products", "measured bisection"),
            ("thermal_pool_gain", "thermal_pool_half", "measured bisection"),
            ("thermal_pool_comparison", "thermal_pool_tie", "common total"),
            ("thermal_pool_return", "thermal_measured_pool", "unchanged datum"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.pool_boundary(copy)

    def test_saturation_dependency_boundary(self):
        audit.saturation_boundary(self.data)
        self.assertEqual(self.args[audit.SATURATION_MODEL], [])
        self.assertEqual(self.args[audit.SATURATION], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("ReachedRows", "RadiusPeak", "actual observations"),
            ("TableLabels", "ReachedRows", "without any filter"),
            ("thermal_reached_fixed", "BlankOn", "common finite stages"),
            ("thermal_retention_period", "RadiusPeak", "arbitrary collections"),
            ("thermal_cold_count", "BlankOn", "response alone"),
            ("thermal_count_split", "ColdVanishes", "contacts alone"),
            ("thermal_blank_advance", "ReachedRows", "without assuming a peak"),
            ("thermal_labels_fixed", "thermal_no_label_copy", "complete set of labels"),
            ("thermal_no_label_copy", "TableLabels", "contact pattern"),
            ("thermal_saturation_return", "polar_closed", "same datum"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data.keys())
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.saturation_boundary(copy)
        for source, missing, msg in [
            ("thermal_reached_fixed", "thermal_reached_together", "common finite stages"),
            ("thermal_retention_period", "thermal_retention_map", "arbitrary collections"),
            ("thermal_cold_count", "thermal_power_to_count", "response alone"),
            ("thermal_blank_count", "thermal_blank_stage", "contacts alone"),
            ("thermal_diagonal_closed", "thermal_blank_advance", "without assuming a peak"),
            ("thermal_labels_fixed", "repeat_cubic", "complete set of labels"),
            ("thermal_no_label_copy", "thermal_contact_pattern", "contact pattern"),
            ("thermal_saturation_return", "thermal_cold_cofinal", "same datum"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.saturation_boundary(copy)

    def test_blank_dependency_boundary(self):
        audit.blank_boundary(self.data)
        self.assertEqual(self.args[audit.BLANK_MODEL], [])
        self.assertEqual(self.args[audit.BLANK], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("BlankOn", "RadiusPeak", "inputs of BlankOn"),
            ("SingleBlank", "PeakRatio", "inputs of SingleBlank"),
            ("SplitBlank", "RadialLe", "inputs of SplitBlank"),
            ("thermal_contact_split", "NearestContact", "perpendicular offsets"),
            ("thermal_blank_stage", "PeakRatio", "before fitting ratios"),
            ("thermal_blank_later", "ShellTotal", "positive continuation"),
            ("thermal_blank_cut", "thermal_blank_ratios", "adding the two ratios"),
            ("thermal_blank_return", "polar_closed", "one selected unit"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.blank_boundary(copy)
        for source, missing, msg in [
            ("thermal_contact_split", "thermal_contact_offset", "perpendicular offsets"),
            ("thermal_blank_stage", "thermal_blank_class", "before fitting ratios"),
            ("thermal_blank_later", "thermal_contact_order", "positive continuation"),
            ("thermal_blank_cut", "thermal_cut_family", "adding the two ratios"),
            ("thermal_blank_return", "thermal_blank_ratios", "one selected unit"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.blank_boundary(copy)

    def test_cut_dependency_boundary(self):
        audit.cut_boundary(self.data)
        self.assertEqual(self.args[audit.CUT_MODEL], [])
        self.assertEqual(self.args[audit.CUT], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("ShellTotal", "ModeReading", "definition of ShellTotal"),
            ("thermal_cut_reference", "TotalReport", "positive report"),
            ("thermal_cut_rise", "thermal_reports_from", "measured quotient"),
            ("thermal_cut_descent", "AmplitudeDecay", "successive emissions"),
            ("thermal_cut_unbounded", "ChannelComposition", "without composition"),
            ("thermal_cut_finite", "thermal_cut_exclude", "finite case"),
            ("thermal_cut_example_window", "thermal_cut_descent", "above the cutoff"),
            ("thermal_cut_return", "RetentionAfter", "shell total criterion"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.cut_boundary(copy)
        for source, missing, msg in [
            ("thermal_cut_reference", "thermal_cut_residual", "positive report"),
            ("thermal_cut_rise", "thermal_weight_quotient", "measured quotient"),
            ("thermal_cut_jump", "thermal_cut_inside", "successive emissions"),
            ("thermal_cut_unbounded", "thermal_cut_power", "without composition"),
            ("thermal_cut_finite", "thermal_cut_equal", "finite case"),
            ("thermal_cut_example_window", "thermal_cut_example_order", "above the cutoff"),
            ("thermal_cut_family", "thermal_ratio_unit", "shell total criterion"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.cut_boundary(copy)


    def test_density_dependency_boundary(self):
        audit.density_boundary(self.data)
        self.assertEqual(self.args[audit.DENSITY_MODEL], [])
        self.assertEqual(self.args[audit.DENSITY], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("ShellSecant", "thermal_density_facts", "definition of ShellSecant"),
            ("thermal_secant_width", "StepLoss", "width coordinates"),
            ("thermal_secant_interval", "thermal_density_between", "quotient shell"),
            ("thermal_density_between", "ShellWeight", "separating shell"),
            ("thermal_density_sharp", "thermal_density_orders", "competing scalar"),
            ("thermal_density_geometry", "ShellSecant", "matched metric"),
            ("thermal_density_orders", "ShellWeight", "both orders"),
            ("thermal_density_return", "EmittedProduct", "radial density result"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.density_boundary(copy)
        for source, missing, msg in [
            ("thermal_secant_interval", "thermal_increment_bracket", "quotient shell"),
            ("thermal_density_between", "thermal_bisect_shell", "separating shell"),
            ("thermal_density_sharp", "thermal_secant_exists", "competing scalar"),
            ("thermal_density_orders", "thermal_order_iff", "both orders"),
            ("thermal_density_test", "thermal_density_gap", "radial density result"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.density_boundary(copy)


    def test_mass_dependency_boundary(self):
        audit.mass_boundary(self.data)
        self.assertEqual(self.args[audit.MASS_MODEL], [])
        self.assertEqual(self.args[audit.MASS], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("ShellLossAt", "PeakRatio", "definition of ShellLossAt"),
            ("EmittedProduct", "ModeReading", "definition of EmittedProduct"),
            ("thermal_mass_identity", "RetentionAfter", "raw and normalized"),
            ("thermal_mass_sup", "thermal_emitted_cut", "one emitted point"),
            ("thermal_mass_family", "CoupledModes", "individual upper values"),
            ("thermal_mass_order", "thermal_entropy_order", "raw quotient"),
            ("thermal_mass_divides", "RetentionAfter", "divisibility"),
            ("thermal_mass_return", "thermal_coupled_return", "mass result from"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.mass_boundary(copy)
        for source, missing, msg in [
            ("thermal_mass_identity", "thermal_mass_scale", "raw and normalized"),
            ("thermal_mass_sup", "thermal_mass_gap", "one emitted point"),
            ("thermal_mass_report", "thermal_emitted_cut", "individual upper values"),
            ("thermal_mass_order", "thermal_mass_ratio", "raw quotient"),
            ("thermal_mass_divides", "thermal_count_square_step", "divisibility"),
            ("thermal_mass_stages", "thermal_mass_later_peak", "both count tests"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.mass_boundary(copy)

    def test_coupled_dependency_boundary(self):
        audit.coupled_boundary(self.data)
        self.assertEqual(self.args[audit.COUPLED_MODEL], [])
        self.assertEqual(self.args[audit.COUPLED], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("CoupledModes", "PeakRatio", "definition of CoupledModes"),
            ("thermal_coupled_complement", "NearestContact", "reciprocal radii"),
            ("thermal_coupled_products", "RetentionAfter", "directly from the spreads"),
            ("thermal_coupled_energy", "RetentionAfter", "energy offset"),
            ("thermal_coupled_band", "thermal_entropy_precision", "four measurements"),
            ("thermal_band_jump", "thermal_entropy_order", "retained diagonal"),
            ("thermal_coupled_growth", "thermal_entropy_apart", "joint order"),
            ("thermal_coupled_return", "thermal_contact_cooling", "coupled result from"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.coupled_boundary(copy)
        for source, missing, msg in [
            ("thermal_coupled_products", "thermal_pair_transfer", "directly from the spreads"),
            ("thermal_coupled_energy", "thermal_mode_raw_identity", "energy offset"),
            ("thermal_coupled_band", "thermal_mode_band", "four measurements"),
            ("thermal_band_jump", "thermal_next_inside", "retained diagonal"),
            ("thermal_coupled_growth", "thermal_coupled_change", "joint order"),
            ("thermal_coupled_return", "thermal_coupled_cut", "coupled result from"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.coupled_boundary(copy)

    def test_contact_dependency_boundary(self):
        audit.contact_boundary(self.data)
        self.assertEqual(self.args[audit.CONTACT_MODEL], [])
        self.assertEqual(self.args[audit.CONTACT], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("NearestContact", "PeakRatio", "definition of NearestContact"),
            ("thermal_nearest_contact", "RetentionAfter", "minimum before"),
            ("thermal_contact_step", "PeakRatio", "original contact"),
            ("thermal_contact_fit", "NearestContact", "complementary fit"),
            ("thermal_contact_response", "thermal_uniform", "finite response"),
            ("thermal_contact_later", "thermal_peak_laws", "actual continuations"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.contact_boundary(copy)
        for source, missing, msg in [
            ("thermal_nearest_contact", "thermal_contact_tie", "minimum before"),
            ("thermal_contact_fit", "thermal_reciprocal_cell", "complementary fit"),
            ("thermal_contact_laws", "thermal_ratio_exchange", "actual continuations"),
            ("thermal_contact_cooling", "thermal_contact_cofinal", "contact cooling proof"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, msg):
                audit.contact_boundary(copy)

    def test_peak_dependency_boundary(self):
        audit.peak_boundary(self.data)
        self.assertEqual(self.args[audit.PEAK_MODEL], [])
        self.assertEqual(self.args[audit.PEAK], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("ModesWithin", "AmplitudeDecay", "definition of ModesWithin"),
            ("PeakRatio", "RetentionAfter", "definition of PeakRatio"),
            ("thermal_peak_modes", "thermal_temperature", "independently of the threshold"),
            ("thermal_weight_growth", "PeakRatio", "weighted endpoints"),
            ("thermal_mode_range", "AmplitudeDecay", "directions of the threshold"),
            ("thermal_later_peak", "AmplitudeDecay", "actual successive observations"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.peak_boundary(copy)
        key = audit.NS + "thermal_later_peak"
        for missing in ("thermal_peak_weight", "thermal_peak_laws", "thermal_retention_add"):
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, "actual successive observations"):
                audit.peak_boundary(copy)

    def test_retained_dependency_boundary(self):
        audit.retention_boundary(self.data)
        self.assertEqual(self.args[audit.RETAINED_MODEL], [])
        self.assertEqual(self.args[audit.RETAINED], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("MatchedRows", "RadiusPeak", "definition of MatchedRows"),
            ("RetainedRows", "RadialLe", "definition of RetainedRows"),
            ("RadiusPeak", "RetainedRows", "definition of RadiusPeak"),
            ("RetentionAfter", "RadiusPeak", "definition of RetentionAfter"),
            ("thermal_retained_evaluation", "thermal_temperature", "physical interpretation"),
            ("thermal_retained_peak", "thermal_peak", "both faces"),
            ("thermal_retention_unique", "thermal_radius_step", "independently of the peak"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.retention_boundary(copy)
        key = audit.NS + "thermal_paired_cells"
        for missing in ("compact_cells", "partner_cells"):
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, "both faces"):
                audit.retention_boundary(copy)

    def test_output_dependency_boundary(self):
        audit.output_boundary(self.data)
        self.assertEqual(self.args[audit.OUTPUT_MODEL], [])
        self.assertEqual(self.args[audit.OUTPUT], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_output_total", "thermal_limit_unique", "actual diagonal outputs"),
            ("thermal_emitted_cut", "ChannelWindow", "independently of the report tests"),
            ("thermal_least_upper", "EmittedLoss", "Separate order from emitted points"),
            ("EmittedLoss", "ModeReading", "definition of EmittedLoss"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.output_boundary(copy)
        key = audit.NS + "thermal_emitted_cut"
        for missing in ["thermal_far", "thermal_far_transfer", "thermal_report_gap"]:
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, "actual diagonal outputs|independently of"):
                audit.output_boundary(copy)

    def test_selection_dependency_boundary(self):
        audit.selection_boundary(self.data)
        self.assertEqual(self.args[audit.SELECTION_MODEL], [])
        self.assertEqual(self.args[audit.SELECTION], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_interval_selection", "thermal_temperature", "from the two tests"),
            ("thermal_reports_from", "ChannelWindow", "composition alone"),
            ("thermal_trial_ratio", "thermal_modes", "before fitting"),
            ("thermal_shell_increments", "UpperTest", "before selection"),
            ("thermal_report_composes", "UpperTest", "independently of selection"),
            ("UpperTest", "thermal_raw_pair", "definition of UpperTest"),
            ("ChannelCoverage", "ChannelLoss", "definition of ChannelCoverage"),
            ("MeasuredChannels", "ModeReading", "definition of MeasuredChannels"),
            ("ChannelComposition", "TotalReport", "definition of ChannelComposition"),
            ("ChannelWindow", "ChannelLoss", "definition of ChannelWindow"),
            ("ReportsFrom", "ChannelWindow", "definition of ReportsFrom"),
            ("TotalReport", "RadialLe", "definition of TotalReport"),
            ("ChannelLoss", "RadialLe", "definition of ChannelLoss"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.selection_boundary(copy)

    def test_interval_dependency_boundary(self):
        audit.interval_boundary(self.data)
        self.assertEqual(self.args[audit.INTERVAL_MODEL], [])
        self.assertEqual(self.args[audit.INTERVAL], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_interval_reweighting", "thermal_energy_laws", "both interval comparisons"),
            ("thermal_interval_join", "StepLoss", "before comparing losses"),
            ("thermal_inner_increments", "thermal_last_secants", "inverse blocks"),
            ("thermal_outer_increments", "thermal_compare_blocks", "common endpoint"),
            ("thermal_raw_pair", "MeanStep", "Measure before comparing"),
            ("thermal_modes", "CountMean", "Measure before comparing"),
            ("CountMean", "ShellRow", "definition of CountMean"),
            ("MeanStep", "ShellRow", "definition of MeanStep"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + extra, self.data)
            copy[key][3] = [*copy[key][3], audit.NS + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.interval_boundary(copy)
        key = audit.NS + "thermal_measured_interval"
        for missing in ["thermal_interval_join", "thermal_weight_end", "thermal_amp_mul"]:
            copy = {**self.data, key: list(self.data[key])}
            self.assertIn(audit.NS + missing, copy[key][3])
            copy[key][3] = [n for n in copy[key][3] if n != audit.NS + missing]
            with self.assertRaisesRegex(ValueError, "same two measured endpoints"):
                audit.interval_boundary(copy)

    def test_factor_dependency_boundary(self):
        audit.factor_boundary(self.data)
        self.assertEqual(self.args[audit.FACTOR_MODEL], [])
        self.assertEqual(self.args[audit.FACTOR], self.args[audit.ENTRY])
        for source, extra, msg in [
            ("thermal_factor_selection", "thermal_temperature", "measured counts"),
            ("thermal_factor_count", "thermal_fit_unique", "before splitting"),
            ("thermal_factor_count", "ModeReading", "before splitting"),
            ("thermal_factor_build", "thermal_factor_recover", "independently of uniqueness"),
            ("thermal_mode_record", "ShellProduct", "before testing products"),
            ("ShellProduct", "FactorPair", "definition of ShellProduct"),
            ("ShellFactor", "ro_positive", "definition of ShellFactor"),
            ("FactorDifferences", "am_mul", "definition of FactorDifferences"),
        ]:
            key = audit.NS + source
            copy = {**self.data, key: list(self.data[key])}
            namespace = audit.JOINT if extra in {"am_mul", "ro_positive"} else audit.NS
            self.assertIn(namespace + extra, self.data)
            copy[key][3] = [*copy[key][3], namespace + extra]
            with self.assertRaisesRegex(ValueError, msg):
                audit.factor_boundary(copy)

    def test_factor_sources(self):
        providers = audit.external_sources()
        self.assertEqual(providers["RHRepeatUnordered"], audit.ROOT / "RHRepeatUnordered.lean")
        self.assertIn("RHShellRadius", providers)
        self.assertTrue(all(path.is_file() for path in providers.values()))

    def test_nat_isolated_to_field_witness(self):
        stats = audit.arithmetic_boundary(self.data)
        self.assertEqual(stats["closed_nat_namespace"], sum(
            n.split(".")[0] == "Nat" for n in audit.lock.closure(self.data, stats["model_entry"])))
        self.assertEqual(self.args[audit.WITNESS], self.args[audit.ENTRY])
        for n in [*audit.PUBLIC, *audit.CLOSED]:
            modified = {**self.data, n: list(self.data[n])}
            modified[n][3] = [*self.data[n][3], "Nat"]
            with self.assertRaisesRegex(ValueError, "Nat bypassed"):
                audit.arithmetic_boundary(modified)

    def test_no_extra_hypothesis(self):
        entry = audit.ENTRY
        self.assertEqual([b[0] for b in self.args[entry]], ["X", "Q", "given"])
        args = {**self.args, entry: self.args[entry] + [["measure", True, "Exists", ["Exists"]]]}
        with self.assertRaisesRegex(ValueError, "Changed input"):
            audit.lock.validate(self.data, args, [entry])

    def test_model_reaches_both_sides(self):
        scope = audit.lock.closure(self.data, audit.MODEL)
        self.assertEqual(self.args[audit.MODEL], [])
        self.assertTrue({audit.NS + n for n in ("thermal_power_cool", "thermal_power_hot",
            "thermal_double", "thermal_samples", "thermal_curvature", "thermal_temperature",
            "thermal_summand", "thermal_gap_step", "thermal_series",
            "thermal_cold_iff", "thermal_survival", "thermal_countergain", "thermal_shell_cold")} <= scope)


if __name__ == "__main__":
    unittest.main()
