"""Exact finite checks of the scaled prime recurrence. Run with python3 -B test_continuants.py."""
import unittest
from itertools import combinations, combinations_with_replacement, permutations, product, zip_longest
from fractions import Fraction
from math import comb, factorial, isqrt, prod


# Integer polynomials in ascending powers of z. The empty tuple represents zero.
ZERO, ONE, Z = (), (1,), (0, 1)
NORMS = (2, 5, 9, 13)


def add(p, q):
    out = [a + b for a, b in zip_longest(p, q, fillvalue=0)]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def mul(p, q):
    if not p or not q:
        return ZERO
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return tuple(out)


def minus_one(p):
    return sum(p[::2]) - sum(p[1::2])


def w_power(k):
    return tuple(comb(k, j) for j in range(k + 1))


def elementary(norms):
    return [sum(map(prod, combinations(norms, k))) for k in range(len(norms) + 1)]


def core(norms):
    """Return T, P, H, V, W by simultaneous updates, including the empty state."""
    p, h, v, w = ONE, ZERO, ZERO, ONE
    for n in norms:
        p, h, v, w = mul((n + 1, 1), p), add(p, mul((n,), h)), w, mul((1, 1), w)
    return add(add(p, mul((-1,), h)), v), p, h, v, w


def weighted_sum(norms, cycle):
    """Average matching weights times d!, to compare integer polynomial sums."""
    d, total = len(norms), ZERO
    for k, ek in enumerate(elementary(norms)):
        for r in range(min(k, d - k) + 1):
            # d! / C(d,r), with the extra cycle factor d/(d-r).
            count = factorial(r) * (d * factorial(d-r-1) if cycle else factorial(d-r))
            weight = (-1)**r * comb(k, r) * comb(d-k, r) * count
            total = add(total, mul((weight * ek,), w_power(d-r-k)))
    return total


def transfer(norms):
    """Left multiply by [[n+z,1],[z,1]] in path order, starting with the identity."""
    a, b, c, d = ONE, ZERO, ZERO, ONE
    for n in norms:
        a, b, c, d = (add(mul((n, 1), a), c), add(mul((n, 1), b), d),
                      add(mul(Z, a), c), add(mul(Z, b), d))
    return add(a, b), add(a, d), add(mul(a, d), mul((-1,), mul(b, c)))


def companion(norms):
    """Successive changes in (U,D), with D=U-H. Return all four entries."""
    a, b, c, d = ONE, ZERO, ZERO, ONE
    for norm in norms:
        alpha = (norm + 1, 1)
        a, b, c, d = (add(mul(alpha, a), mul((-1,), c)), add(mul(alpha, b), mul((-1,), d)),
                      mul((norm,), a), mul((norm,), b))
    return a, b, c, d


def selector_trace(slots):
    """Coefficient of the selected labelled variables in the companion trace."""
    a, b, c, d = ONE, ZERO, ZERO, ONE
    for selected in slots:
        # M(n) = B0 + n B1, with B0 = [[1+z,-1],[0,0]], B1 = [[1,0],[1,0]].
        if selected:
            a, b, c, d = a, b, a, b
        else:
            a, b, c, d = (add(mul((1, 1), a), mul((-1,), c)),
                          add(mul((1, 1), b), mul((-1,), d)), ZERO, ZERO)
    return add(a, d)


def continuant(norms):
    """Tridiagonal determinant with diagonal n+z+1 and adjacent products n."""
    prev, cur = ZERO, ONE
    for i, n in enumerate(norms):
        term = mul((-norms[i - 1],), prev) if i else ZERO
        prev, cur = cur, add(mul((n + 1, 1), cur), term)
    return cur


def evaluate(poly, x):
    return sum(a * x**i for i, a in enumerate(poly))


def pencil_det(matrix, weights, z):
    """Bareiss elimination for A + z diag(weights), with nonzero leading minors."""
    a = [row[:] for row in matrix]
    for i, weight in enumerate(weights):
        a[i][i] += z * weight
    previous = 1
    for k in range(len(a) - 1):
        pivot = a[k][k]
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                a[i][j], rem = divmod(pivot * a[i][j] - a[i][k] * a[k][j], previous)
                if rem:
                    raise ArithmeticError("nonexact Bareiss division")
        previous = pivot
    return a[-1][-1]


def doubled_gram(norms, turn):
    """Realify L with boundary turn*i and scale columns by sqrt(prefix products).

    Each row now has a common radical. Its outer product is integral, even
    for nonsquare norms. The last diagonal multiplier is the full norm.
    """
    d = len(norms)
    weights = [1]
    for n in norms + norms[:-1]:
        weights.append(weights[-1] * n)
    gram = [[0] * (2*d) for _ in weights]
    for i in range(2*d):
        if i + 1 == 2*d:
            factor, row = 1, ((i, prod(norms)), (0, turn))
        else:
            factor = weights[i+1]
            row = ((i, 1), (i+1, -turn if i+1 == d else 1))
        for (j, a), (k, b) in product(row, repeat=2):
            gram[j][k] += factor * a * b
    return gram, weights


class ContinuantTest(unittest.TestCase):
    def test_quarter_shifts_at_sample(self):
        from check_coefficients import locate, quarter_determinants, zeta
        rho = locate(.46 + 14.1j)
        self.assertLess(abs(zeta(rho)), 1e-10)
        shared, local = quarter_determinants(rho)
        self.assertLess(abs(shared-evaluate(transfer((2,5))[1],(2*rho-1)**2)), 1e-7)
        self.assertLess(abs(shared-631478.1571001462), 1e-6)
        self.assertLess(abs(local-1.556921334382166), 1e-8)

    def test_negative_example_quadrance(self):
        from check_coefficients import split_projectors
        h, eta, _, norm = split_projectors((-1,-2),(-1,-5))
        self.assertAlmostEqual(h, 3)
        self.assertAlmostEqual(eta, 45/68)
        self.assertAlmostEqual(1-eta, 23/68)
        self.assertAlmostEqual(norm, 2*(45/68)*(23/68))

    def test_two_defects_one_compact_cell(self):
        # Small Gaussian integers keep each complex product exact in binary64.
        # Clear the common leading coefficient by choosing b=a*u and c=a*v.
        values = [complex(i,j) for i,j in product(range(-2,3),repeat=2)]
        for u,v in product(values,repeat=2):
            d = int((1+u*u.conjugate()+v*v.conjugate()).real)
            h = 1+u*u+v*v
            m = int(u.imag**2+v.imag**2+(u*v.conjugate()).imag**2)
            n = int((h*h.conjugate()).real)
            mixed = h*h*h
            self.assertEqual(d*d-n,4*m)
            self.assertEqual(d-h.real,2*(u.imag**2+v.imag**2))
            self.assertEqual(2*d**3*(d**3-mixed.real),
                             (d**3-mixed.real)**2+mixed.imag**2+4*m*(d**4+d*d*n+n*n))
            self.assertGreaterEqual(d**3-mixed.real,2*d*m)
            self.assertEqual(mixed==d**3,(-2*u).imag==(-5*v).imag==0)
            self.assertEqual(mixed.real>=d**3,mixed==d**3)
            for a in (1,-1j,2+1j):
                b,c = a*u,a*v
                diagonal = a*a.conjugate()+b*b.conjugate()+c*c.conjugate()
                pair_cleared = a*a.conjugate()*diagonal
                triangle_cleared = a.conjugate()**2*(a*a+b*b+c*c)
                self.assertEqual(triangle_cleared,(a*a.conjugate())**2*h)
                self.assertEqual(triangle_cleared==pair_cleared,mixed==d**3)

    def test_two_five_mirror_projectors(self):
        from math import log, pi
        from check_coefficients import mirror_projectors

        # An orthogonal mirror really can commute for arbitrary coordinates.
        self.assertEqual(mirror_projectors(1j,0),(0,0,0))
        control = (log(2)+2j*pi)/log(3)
        samples = [control,1-control,1/3+1j*pi/log(27)]
        samples.extend(complex(i/20,t) for i in range(21)
                       for t in (0,0.125,pi/log(2),pi/log(5),14.134725,64))
        for s in samples:
            u,v = ((1-n**(-s))*(1-n**(s-1)) for n in (2,5))
            d = 1+abs(u)**2+abs(v)**2
            h = 1+u*u+v*v
            overlap, minus_trace, norm = mirror_projectors(u,v)
            self.assertGreater(h.real,3*d/7)
            self.assertGreater(overlap.real,9/49)
            self.assertAlmostEqual(overlap,abs(h/d)**2,places=12)
            self.assertAlmostEqual(minus_trace,norm,places=12)
            self.assertAlmostEqual(norm,2*overlap*(1-overlap),places=12)
            if s.real==0.5 or s.imag==0:
                self.assertLess(norm,1e-24)
            else:
                self.assertGreater(norm,1e-12)

    def test_two_five_split_projectors(self):
        from math import log, pi
        from check_coefficients import projector_comparison, split_projectors

        # An exact comparison on two rational columns, with mixed entry 3.
        one = Fraction(1)
        self.assertEqual(projector_comparison((one,2*one,2*one),(one,one/2,one/2)),
                         (Fraction(2,3),Fraction(4,9),Fraction(4,9)))
        heights = (0,0.125,pi/log(2),pi/log(5),14.134725,64)
        for i,t in product(range(21),heights):
            s = complex(i/20,t)
            two,five = ((n**s,n**(1-s)) for n in (2,5))
            d = 2*s.real-1
            for j,k in product((1,-1),repeat=2):
                h,eta,minus,norm = split_projectors(two[::j],five[::k])
                # A single swap reverses just one exponent.
                expected = 9/((1+2**(j*d)+5**(k*d))*(1+2**(-j*d)+5**(-k*d)))
                self.assertAlmostEqual(h,3,places=12)
                self.assertAlmostEqual(eta,expected,places=12)
                self.assertAlmostEqual(minus,norm,places=12)
                self.assertAlmostEqual(norm,2*expected*(1-expected),places=12)
                if s.real==0.5:
                    self.assertLess(norm,1e-24)
                else:
                    self.assertGreater(norm,1e-12)

    def test_two_five_unordered_denominators(self):
        from check_coefficients import projector_comparison
        from math import log, sinh, cosh

        # Independent rational columns, each paired with its entrywise inverse.
        # Either local split can lie on the unit circle independently.
        one = Fraction(1)
        for x,y in product((one,one/3,2*one,3*one/2,-2*one),repeat=2):
            a,b = x*x,y*y
            e,f = a+1/a,b+1/b
            def denominator(z):
                eta, minus, norm = projector_comparison((one,x,z),(one,1/x,1/z))
                self.assertEqual(minus,norm)
                self.assertEqual(norm,2*eta*(1-eta))
                return 9/eta
            first,second = denominator(y),denominator(1/y)
            self.assertEqual(first+second,6+2*(e+f)+e*f)
            self.assertEqual((first-second)**2,(e*e-4)*(f*f-4))
            self.assertEqual(first==second, a==1 or b==1)
            self.assertEqual(first==9, a==1 and b==1)

        # Common exponent, both relative orderings, including strip limits.
        for i in range(101):
            t = i/100
            a,b = 2**t,5**t
            small = (1+a+b)*(1+1/a+1/b)
            large = (1+a+1/b)*(1+1/a+b)
            self.assertAlmostEqual(large-small,4*sinh(t*log(2))*sinh(t*log(5)),places=12)
            self.assertAlmostEqual(small,3+2*sum(cosh(t*log(n)) for n in (2,5,5/2)),places=12)
            self.assertGreaterEqual(large-small+1e-13,4*t*t*log(2)*log(5))
            self.assertLessEqual(large-small,36*t*t/5+1e-13)

    def test_defect_intervals(self):
        from math import cosh, log, pi, sqrt
        from check_coefficients import column_ratio, interval_length, oblique_reading, split_columns
        with self.assertRaises(ValueError):
            interval_length(2,0,1)
        for n in (2,5):
            for u in ((1-1/sqrt(n))**2, 1, (1+1/sqrt(n))**2):
                self.assertAlmostEqual(interval_length(n,1j,u*1j),1)
            for u in (0,1+0.1j,2+2/n):
                self.assertGreater(interval_length(n,1,u),1)
        for x,t in product((0,0.125,0.5,0.625,1),(0,pi/log(2),pi/log(5),14.134725,64)):
            s=complex(x,t)
            pairs={n:(n**s,n**(1-s)) for n in (2,5)}
            distances={}
            for n,(u,v) in pairs.items():
                coeff=(1-1/u)*(1-1/v)
                for scale in (1,-1j,2+3j):
                    distances[n]=interval_length(n,scale,scale*coeff)
                    self.assertAlmostEqual(distances[n],cosh((x-0.5)*log(n)),places=12)
            ratios=[]
            for i,j in product((1,-1),repeat=2):
                a,b=split_columns(pairs[2][::i],pairs[5][::j])
                r,_,_=oblique_reading(a,b)
                ratios.append(column_ratio(r,b))
            mean=(1+8*(distances[2]*distances[5])**2)/9
            self.assertAlmostEqual(sum(ratios)/4,mean,places=12)
            self.assertEqual(mean<1+1e-12,x==0.5)

    def test_negative_deletions_and_norm_probe(self):
        from check_coefficients import oblique_reading, split_columns
        for n in (2,5):
            u,v=Fraction(-1),Fraction(-n)
            b,h=1-1/u,1-1/v
            self.assertEqual(u*v,n)
            self.assertEqual(-n*b*h,u+v-n-1)
            self.assertEqual(-n*b*h,-2*(n+1))
        for two,five,ratio in [((-1,-2),(-1,-5),Fraction(68,45)),
                               ((1+1j,1-1j),(2+1j,2-1j),1)]:
            a,b=split_columns(two,five)
            r,residual,skew=oblique_reading(a,b)
            rb=tuple(sum(x*y for x,y in zip(row,b)) for row in r)
            self.assertAlmostEqual(residual,0)
            self.assertAlmostEqual(sum(abs(x)**2 for x in rb)/sum(abs(x)**2 for x in b),ratio)
            self.assertAlmostEqual(1+2*skew,ratio)

    def test_reciprocal_idempotent(self):
        from check_coefficients import oblique_reading, projector_comparison
        one = Fraction(1)
        for a,b in product((one,-one,2*one,-3*one,one/2),repeat=2):
            left,right = (one,a,b),(one,1/a,1/b)
            r,residual,skew = oblique_reading(left,right)
            eta,_,_ = projector_comparison(left,right)
            self.assertEqual(residual,0)
            self.assertEqual(sum(r[i][i] for i in range(3)),1)
            self.assertEqual((1+2*skew)*eta,1)
            self.assertEqual(skew==0,abs(a)==abs(b)==1)
            for length in range(1,5):
                for indices in product(range(3),repeat=length):
                    self.assertEqual(prod(r[i][j] for i,j in zip(indices,indices[1:]+indices[:1])),
                                     one/3**length)

    def test_positive_prime_modification(self):
        # Polynomial in w=27^(-s). The two reflections send w to 1/(27w).
        polynomial = mul((1, 3), (1, 9))
        self.assertEqual(polynomial, (1, 12, 27))
        for w in [Fraction(-1, 3), Fraction(-1, 9), Fraction(2, 7), Fraction(-3, 8)]:
            def value(t):
                return sum(a*t**j for j, a in enumerate(polynomial))
            self.assertEqual(value(w), 27*w**2*value(1/(27*w)))
            self.assertEqual(value(w) == 0, w in (Fraction(-1, 3), Fraction(-1, 9)))

        # Check the deletion identities coefficient by coefficient. Multiplying
        # by (1-n^(-s)) subtracts the shifted sequence at multiples of n.
        def coeff(m):
            return sum(a for j, a in enumerate(polynomial) if m % (27**j) == 0)

        for m in range(1, 7291):
            c = coeff(m)
            self.assertGreater(c, 0)
            self.assertEqual(c, 1 + 12*(m % 27 == 0) + 27*(m % 729 == 0))
            single = [coeff(m//n) if m % n == 0 else 0 for n in (2, 5)]
            for n, shifted in zip((2, 5), single):
                self.assertEqual(c-shifted, c if m % n else 0)
            double = c-sum(single)+(coeff(m//10) if m % 10 == 0 else 0)
            self.assertEqual(double, c if m % 2 and m % 5 else 0)
        self.assertNotEqual(coeff(3)*coeff(9), coeff(27))

    def test_coefficient_ray_and_diamond(self):
        # Gaussian integers. a=10 clears the two denominators 2 and 5.
        values=(0,1,-1,1+1j,1-1j,3,6,-2j)
        for A,B in product(values,repeat=2):
            a,b,c=10,5*(3-A),2*(6-B)
            self.assertEqual((2*b+(A-3)*a,5*c+(B-6)*a),(0,0))
            n=sum((u*v.conjugate()-v*u.conjugate()).imag**2
                  for u,v in ((a,b),(b,c),(c,a)))
            self.assertEqual(n==0,A.imag==B.imag==0)
            S,T=A+B,A*B-7
            self.assertEqual(S.imag==T.imag==0,n==0 or A.conjugate()==B)
            if (A,B)==(1+1j,1-1j):
                self.assertEqual((S,T),(2,-5))
                self.assertGreater(n,0)

    def test_quarter_turn_determinant(self):
        paths = [p for d in range(1, 5) for p in product(NORMS, repeat=d)]
        for path in paths + [(2, 5, 5, 9, 13), (2,)*6, NORMS*2]:
            trace = transfer(path)[1]
            for turn in (-1, 1):
                gram, weights = doubled_gram(path, turn)
                # Degree at most 2d on both sides. These 2d+1 exact values
                # certify polynomial equality. Both unsquared factors are monic.
                for z in range(2*len(path) + 1):
                    self.assertEqual(pencil_det(gram, weights, z),
                                     prod(weights) * evaluate(trace, z)**2, (path, turn, z))

    def test_open_jacobi_weights_and_boundary(self):
        for path in ((2,), (2, 5), (2, 5, 2), NORMS, NORMS*2):
            d = len(path)
            jacobi = [[0] * d for _ in path]
            weights = [1]
            for i, n in enumerate(path):
                jacobi[i][i] = n + 1
                if i + 1 < d:
                    jacobi[i][i+1], jacobi[i+1][i] = n, 1
                    weights.append(weights[-1] * n)
            for i, j in product(range(d), repeat=2):
                self.assertEqual(weights[i] * jacobi[i][j], weights[j] * jacobi[j][i])
            for z in range(d + 1):
                self.assertEqual(pencil_det(jacobi, [1]*d, z), evaluate(continuant(path), z))
            if path == (2, 5, 2):
                # Proposed corners -i*n_d and +i would require these to agree.
                self.assertNotEqual(weights[0] * path[-1], weights[-1])

    def test_core_nonreal_roots_at_four_equal_norms(self):
        self.assertEqual(core((2,)*4)[0], (17, 68, 46, 12, 1))
        self.assertEqual(transfer((2,)*4)[1], (17, 60, 46, 12, 1))
        for n in NORMS:
            f, z = core((n,)*4)[0], -n-1
            first = [i * f[i] for i in range(1, len(f))]
            second = [i * first[i] for i in range(1, len(first))]
            # A real-rooted f would give (f')² - f f'' = f² sum 1/(z-root)² >= 0.
            self.assertEqual(evaluate(first, z)**2 - evaluate(f, z)*evaluate(second, z), -12*n**4)
            self.assertLess(evaluate(f, z), 0)
            self.assertGreater(evaluate(f, 0), 0)

    def test_local_euler_factor(self):
        # With D = 1 - (z+n+1)X + nX², the U_j are coefficients of 1/D.
        # The traces of positive powers are coefficients of -X D'/D.
        for n in NORMS:
            prev, cur = ZERO, ONE
            for j in range(1, 13):
                u, trace, _ = transfer((n,)*j)
                lead = mul((n+1, 1), cur)
                self.assertEqual(u, add(lead, mul((-n,), prev)))
                self.assertEqual(trace, add(lead, mul((-2*n,), prev)))
                self.assertEqual(u[0], sum(n**k for k in range(j+1)))
                self.assertEqual(trace[0], n**j + 1)
                prev, cur = cur, u

    def test_cleared_denominator_and_shared_correction(self):
        for n in NORMS:
            def local(X, z):
                return 1 - (n+1+z)*X + n*X*X
            X = Fraction(1, n)
            for z in (0, -n-1, -1, 1, 9):
                self.assertEqual(n * local(X, z), -z)
                self.assertEqual(local(X, z) == 0, z == 0)
                if evaluate(transfer((n,))[1], z) == 0:
                    self.assertEqual(local(X, z), 1+X)
            for s in (1, 2, 3):
                z = (2*s-1)**2
                Y = X**(s+1)
                B = (1-Y)*(1-X**s)
                self.assertEqual(local(Y, z), B*(1-z*Y/B))
                a, u = n**s, n*X**s
                self.assertEqual(local(X, a+u-n-1), (1-X**s)*(1-a*X))

    def test_line_distance(self):
        # Twice the coordinates of s and r, with r on the line.
        for a,b,t in product(range(-5,6), repeat=3):
            s, r = complex(a,b)/2, complex(1,t)/2
            x = s-r
            c = s+s.conjugate()-1
            v = x-x.conjugate()
            four_norm = 4*x*x.conjugate()
            self.assertEqual(four_norm, c*c+v*v.conjugate())
            self.assertGreaterEqual(four_norm.real, (a-1)**2)

    def test_deletion_and_two_faces(self):
        # All arithmetic stays in small Gaussian integers. A nontrivial
        # real-real split and the exchanged split both occur.
        axis = [complex(a,b) for a,b in product(range(-3,4),repeat=2) if a or b]
        cases = set()
        for u,v in product(axis,repeat=2):
            n = u*v
            if n not in (2,5):
                continue
            p = 1+1j if n==2 else 2+1j
            z = u+v-n-1
            for d,g in product((1,2j,1-1j),repeat=2):
                a,c = u*d,v*g
                b,h = a-d,c-g
                x,y = a*c,b*h
                self.assertEqual(n*y+z*x,0)
                paired = (y*x.conjugate()).imag == 0
                self.assertEqual(paired, z.imag == 0)
                t = p*d
                unit = t*t.conjugate() == a*a.conjugate()
                self.assertEqual(unit, u.conjugate()==v)
                self.assertEqual(paired, unit or u.imag==v.imag==0)
                self.assertEqual(unit, paired and (v-u).real==0)
                cases.add((paired,unit))
                for scale in (1j,2+1j,-3):
                    self.assertEqual(p*(scale*a-scale*b)*a,t*(scale*a))
        self.assertEqual(cases,{(True,True),(True,False),(False,False)})

    def test_mirror_distance_and_labels(self):
        def norm(a):
            return (a*a.conjugate()).real
        axis = [complex(a,b) for a,b in product(range(-4,5),repeat=2)]
        for x,c in product(axis,repeat=2):
            if c==0:
                continue
            s = x*c.conjugate()
            # Cubic comparisons are made before the injective
            # reciprocal operation on the partner.
            same = all((1+k*s)**3 == (1+k*s.conjugate())**3 for k in (1,-1,2,-2))
            self.assertEqual(same, s.imag==0)
            self.assertEqual(same, norm(x-1j*c)==norm(x+1j*c))
            self.assertEqual(norm(x+1j*c)-norm(x-1j*c),4*s.imag)

    def test_deletion_first_two_coefficients(self):
        # R = y/x, D = R'/log n, with y=x R and dy=x D + dx R.
        # Work with n R and n D to keep every value integral.
        for u,v in ((1+1j,1-1j),(1j,-2j),(2+1j,2-1j),(-1,-5)):
            n = u*v
            R,D = n+1-u-v,v-u
            for x,dx in product((1,1j,2-3j),repeat=2):
                y,dy = x*R,x*D+dx*R
                self.assertEqual(dy*x-y*dx,x*x*D)
                self.assertEqual(R.imag**2+D.real**2, ((u-v.conjugate())*(u.conjugate()-v)).real)
                for c,dc in ((1j,-2),(2+1j,3j)):
                    X,Y = c*x,c*y
                    dX,dY = c*dx+dc*x,c*dy+dc*y
                    self.assertEqual(dY*X-Y*dX,X*X*D)

    def test_two_five_coefficients(self):
        # Exact truncated power series. The paired series vanishes through
        # degree r-1. Derivatives of the two deletion factors cannot contribute
        # at degree r. Check the two diamond outputs without division.
        for r in range(1,10):
            base = (0,)*r+(2+3j, -4, 9j)
            for a,b in product((2j,1+1j,-3+2j,3),repeat=2):
                u, v = (a,3,7j), (b,-1j,1)
                c1 = base[r]
                c2 = mul(base,u)[r]
                c5 = mul(base,v)[r]
                c10 = mul(base,mul(u,v))[r]
                self.assertEqual(c10*c1,c2*c5)
                A, B = 3-2*a, 6-5*b
                self.assertEqual((A+B)*c1,9*c1-2*c2-5*c5)
                self.assertEqual((A*B-7)*c1,11*c1-12*c2-15*c5+10*c10)

    def test_paired_energy_from_discriminant(self):
        # u v=n. Scale X to clear denominators in v and Y. Products of
        # Gaussian integers are exact here. Square the modulus using ints.
        def norm(z):
            a,b = int(z.real),int(z.imag)
            self.assertEqual(z,complex(a,b))
            self.assertLess(max(abs(a),abs(b)),2**52)
            return a*a+b*b

        signs = set()
        for a,b in product(range(-3,4), repeat=2):
            u = complex(a,b)
            if u==0:
                continue
            k = norm(u)
            for c in (1,1j,2-3j):
                X = 10*c*k
                for n,p in ((2,1+1j),(5,2+1j),(4,2)):
                    U,V = X*u,10*c*n*u.conjugate()
                    self.assertEqual(U*V,n*X*X)
                    Y = (n+1)*(X/n)-U/n-V/n
                    B = (n+1)*X-n*Y
                    delta = B*B-4*n*X*X
                    self.assertEqual(delta,(V-U)**2)
                    disc = isqrt(norm(delta))
                    self.assertEqual(disc**2,norm(delta))
                    self.assertEqual(disc,norm(V-U))
                    H = Fraction(norm(B)+disc,2*n)
                    self.assertEqual(n*H,norm(U)+norm(V))
                    self.assertEqual(H,norm(p*(V/n))+norm(p*(U/n)))
                    self.assertEqual(n*(H-2*norm(X)),norm(V-X*u.conjugate()))
                    self.assertEqual(H,norm(X)*(Fraction(k,n)+Fraction(n,k)))
                    self.assertEqual(H==2*norm(X),k==n)
                    signs.add((H==2*norm(X),delta==0))
        self.assertEqual(signs,{(True,True),(True,False),(False,False)})

    def test_polar_quadrance_minimum(self):
        # P=(1,-1,0), X=(a,b,h), Z=(c,c,w). Use integer vectors so
        # the equality test includes the case with X parallel to P.
        cases = set()
        for a,b,h in product(range(-2,3),repeat=3):
            mass = a*a+b*b+h*h
            if not mass:
                continue
            t = Fraction((a-b)**2,2*mass)
            for c,w in product(range(-2,3),repeat=2):
                zz = 2*c*c+w*w
                if not zz:
                    continue
                quadrance = 1-Fraction(((a+b)*c+h*w)**2,mass*zz)
                residual = (a+b)*w-2*h*c
                self.assertEqual(quadrance-t,Fraction(residual**2,2*mass*zz))
                cases.add((a+b==0 and h==0,quadrance==t))
        self.assertEqual(cases,{(True,True),(False,True),(False,False)})

    def test_defect_projection_order(self):
        # u has squared norm k, v=n/u. The common complex phase
        # cancels, giving the ray (n,k,0) for (v,u*,0).
        def compare(n,k):
            E = k/n+n/k
            t = (n-k)**2/(2*(n*n+k*k))
            self.assertEqual(E*(1-2*t),2)
            return E,t
        orders = set()
        for p,q in product(range(1,21),repeat=2):
            H,t = compare(2,Fraction(p,4))
            J,s = compare(5,Fraction(q,3))
            self.assertEqual(J-H,H*J*(s-t))
            self.assertEqual(J<=H,s<=t)
            orders.add((s<t,t<s))
        self.assertEqual(orders,{(True,False),(False,True),(False,False)})
        self.assertEqual(compare(2,Fraction(9,4)),compare(5,Fraction(90,16)))
        self.assertEqual(compare(2,Fraction(9,4))[1],Fraction(1,290))

    def test_two_five_marker_orbit(self):
        # k = |u|^2 and v = n/u. Compute the displayed equations
        # independently from the squared norm and the polar formula.
        def marker(n,k):
            energy = k/n+n/k
            t = (n-k)**2/(2*(n*n+k*k))
            radius = n/(k+n*n/k)
            self.assertEqual(radius+t,Fraction(1,2))
            self.assertEqual(radius*energy,1)
            self.assertTrue(0 < radius <= Fraction(1,2))
            self.assertEqual(radius==Fraction(1,2),k==n)
            return energy,t,radius,(1+radius)**3,1/(1-radius)**3

        cases = set()
        for i,j in product(range(1,26),repeat=2):
            E,t,r,K,L = marker(2,Fraction(i,4))
            F,s,u,A,B = marker(5,Fraction(j,4))
            scale = A/K
            p,m = (1+r)/(1+u),(1-r)/(1-u)
            self.assertEqual((p-m)*(1-u*u),2*(s-t))
            self.assertEqual(p<=m,F<=E)
            self.assertEqual(p==m,E==F)
            self.assertEqual(p==m,p==m==1)
            self.assertEqual((p**3,m**3),(K/A,B/L))
            self.assertEqual(E==F,t==s)
            self.assertEqual(t==s,r==u)
            self.assertEqual(scale*L==B,t==s)
            self.assertEqual(scale==1,t==s)
            a,b = 1-r*r,1-u*u
            self.assertEqual((A*L-K*B)/(L*B),(s-t)*(r+u)*(a*a+a*b+b*b))
            for sign in (-1,1):
                first, second = 3*sign/(1+sign*r),3*sign/(1+sign*u)
                self.assertEqual(first<=second,E<=F)
                self.assertEqual(first==second,E==F)
                self.assertEqual((second-first)*(1+sign*r)*(1+sign*u),3*(s-t))
            cases.add((t<s,t>s,t==s==0))
        self.assertEqual(cases,{(False,False,True),(False,False,False),
                                (True,False,False),(False,True,False)})
        # Equal nonzero minima can occur without a shared exponent.
        E,t,r,K,L = marker(2,Fraction(1))
        self.assertEqual((E,t,r,K,L),marker(5,Fraction(5,2)))
        self.assertEqual((t,r),(Fraction(1,10),Fraction(2,5)))

    def test_equal_transverse_traces_for_independent_splits(self):
        # Gaussian rational coordinates for (1+i/2) times each prime.
        # The second root is 4/5 times the conjugate of the first.
        for n, a, b in [(2,1,3),(5,3,4)]:
            x,y = Fraction(a,2),Fraction(b,2)
            c,d = Fraction(4,5)*x,-Fraction(4,5)*y
            self.assertEqual((x*c-y*d,x*d+y*c),(n,0))
            self.assertNotEqual((x,-y),(c,d))
            E = (x*x+y*y+c*c+d*d)/n
            self.assertEqual(E,Fraction(41,20))
            self.assertEqual(Fraction(1,2)-1/E,Fraction(1,82))
            self.assertEqual(3/(1+1/E),Fraction(123,61))
            self.assertEqual(-3/(1-1/E),Fraction(-41,7))

    def test_motion_common_powers(self):
        from math import log, sqrt
        from check_coefficients import motion_scale
        upper = 8*log(10)*log(2.5)/3
        for height in (0,14.134725,1024):
            previous, bound = 0, upper
            for i in range(101):
                d = i/200
                for shift in (-d,d):
                    rho = 0.5+shift+1j*height
                    radii = []
                    for n in (2,5):
                        a = n**rho+n**(1-rho)
                        radii.append(2*n/(abs(a)**2+abs(a*a-4*n)))
                    r,u = radii
                    x,y = (sqrt(r),0),(1j*sqrt(u/2),sqrt(u/2))
                    p,m = (motion_scale(x,y,sign) for sign in (1,-1))
                    self.assertAlmostEqual((p-m)*(1-u*u),2*(r-u),places=12)
                    if not i:
                        self.assertAlmostEqual(p,1,places=12)
                        self.assertAlmostEqual(m,1,places=12)
                        continue
                    self.assertGreater(p-m,previous)
                    ratio = (p-m)/d**2
                    self.assertLess(ratio,bound)
                    self.assertGreaterEqual(ratio,1872/1085-1e-10)
                    if i==100:
                        self.assertAlmostEqual(ratio,1872/1085,places=11)
                if i:
                    previous, bound = p-m, ratio

    def test_transverse_common_powers(self):
        # Recover each energy from a single paired trace, then measure
        # the connection change, with no restriction to zeros.
        from math import log
        from check_coefficients import transverse_trace
        C = log(10)*log(2.5)
        for sign, lower in ((1,324/217),(-1,36/7)):
            upper = 12*C/(2+sign)**2
            for height in (0,0.25,14.134725,256,16384):
                previous = upper
                for i in range(101):
                    d = i/200
                    for shift in (-d,d):
                        s = 0.5+shift+1j*height
                        readings = []
                        for n in (2,5):
                            a = n**s+n**(1-s)
                            r = 2*n/(abs(a)**2+abs(a*a-4*n))
                            readings.append(transverse_trace(r,sign))
                        gap = readings[1]-readings[0]
                        if not i:
                            self.assertAlmostEqual(gap,0,places=12)
                            continue
                        ratio = gap/d**2
                        self.assertLess(ratio,previous)
                        self.assertGreaterEqual(ratio,lower-1e-10)
                        if i==100:
                            self.assertAlmostEqual(ratio,lower,places=11)
                    if i:
                        previous = ratio

    def test_marker_strip_bound(self):
        # Rational part of the uniform estimate, including both endpoints.
        for i,j in product(range(51),repeat=2):
            E,F = 2+Fraction(i,100),2+Fraction(8*j,125)
            if E > F:
                continue
            gap = (1-1/F**2)**3-(1-1/E**2)**3
            self.assertGreaterEqual(gap,Fraction(27,32)*(F-E)/(E*F))
            self.assertLessEqual(E*F,13)
            # Construct the two diagonal responses from the radial and
            # transverse coefficients separately on each face.
            def radial_det(energy,sign):
                d = 1+sign/energy
                return (1/d-sign/(d*d*energy))*(1/d)
            plus = radial_det(F,1)/radial_det(E,1)-1
            minus = radial_det(E,-1)/radial_det(F,-1)-1
            self.assertEqual(plus==0,E==F)
            self.assertEqual(minus==0,E==F)
            self.assertGreaterEqual(plus,2*(F-E)/13)
            self.assertGreaterEqual(minus,5*(F-E)/13)
            # Fixed transverse unit. The two contraction terms are 1/D
            # from the radial column and 2/D from the transverse column.
            for sign in (-1,1):
                d2,d5 = 1+sign/E,1+sign/F
                def trace(d):
                    # Values of R(f,f,B e,e) and R(f,f,B f,f).
                    return sign*(d*d/d**3 + 2*d/d**2)
                diff = trace(d5)-trace(d2)
                self.assertEqual(diff,3*(1/E-1/F)/(d2*d5))
                self.assertEqual(diff==0,E==F)
                self.assertGreaterEqual(diff,(Fraction(4,39) if sign==1 else Fraction(5,13))*(F-E))

    def test_two_five_incidence_product(self):
        # Scale the projective representatives by independent Gaussian
        # integers. All products stay integral, well below 2**53.
        def norm(z):
            return int((z*z.conjugate()).real)

        def row(p, q, scale):
            return scale*p, scale*q

        def mass(x):
            return norm(x[0])+norm(x[1])

        def minimum(x):
            return Fraction(norm(x[0]-x[1]), 2*mass(x))

        def quadrance(x, y):
            h = x[0]*y[0].conjugate()+x[1]*y[1].conjugate()
            return 1-Fraction(norm(h), mass(x)*mass(y))

        def volume(x, y, scale):
            return scale*(x[0]*y[1]-x[1]*y[0])

        cases = set()
        for a,b,c,d in product(range(1,6),repeat=4):
            x,y = row(a,b,2-1j),row(c,d,-1+3j)
            gap = minimum(x)-minimum(y)
            direct,exchanged = quadrance(x,y),quadrance(x,y[::-1])
            self.assertEqual(gap**2,direct*exchanged)
            self.assertEqual((direct==0,exchanged==0),(a*d==b*c,a*c==b*d))
            self.assertEqual((quadrance(x[::-1],y),quadrance(x[::-1],y[::-1])),
                             (exchanged,direct))
            for scale in (1,1j,2+3j):
                mixed = volume(x,y,scale)*volume(x,y[::-1],scale).conjugate()
                self.assertEqual(mixed.imag,0)
                self.assertEqual(mixed.real, gap*norm(scale)*mass(x)*mass(y))
            cases.add((direct==0,exchanged==0))
        self.assertEqual(cases,set(product((False,True),repeat=2)))

    def test_two_orderings_of_the_norm_ten_split(self):
        # Exact Gaussian rationals. u=a(1+i), x=b(2+i), v=2/u, y=5/x.
        def times(z,w):
            return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
        def star(z):
            return z[0],-z[1]
        def energy(z,n):
            mass=times(z,star(z))[0]
            return mass/n+n/mass
        def pencil(z,eps):
            # Coordinate order on the transverse plane, R(a,b)=eps*(-b*,a*).
            return (-eps*z[1].conjugate(),eps*z[0].conjugate())
        def value(z,eps):
            c,d=pencil(z,eps),pencil((1,1),eps)
            a,b=pencil((0,1),eps),pencil((1,0),eps)
            def det(x,y):
                return x[0]*y[1]-x[1]*y[0]
            return det(c,a)*det(d,b),det(c,b)*det(d,a)
        samples={Fraction(i,j) for i in range(1,6) for j in range(1,6)}
        cases=set()
        examples={(1,1):(0,0),(2,2):(0,150),(2,Fraction(1,2)):(Fraction(-75,8),0),
                  (2,1):(Fraction(-15,2),30),(2,3):(Fraction(25,2),350)}
        for a,b in product(samples,repeat=2):
            u,v=(a,a),(1/a,-1/a)
            x,y=(2*b,b),(2/b,-1/b)
            h,k=times(x,v),times(y,u)
            m,n=times(x,u),times(y,v)
            self.assertEqual(times(u,v),(2,0))
            self.assertEqual(times(x,y),(5,0))
            self.assertEqual(times(h,k),(10,0))
            self.assertEqual(times(m,n),(10,0))
            gaps=[times(root,star(root))[0]-10 for root in (h,m)]
            if (a,b) in examples:
                self.assertEqual(tuple(gaps),examples.pop((a,b)))
            raw=20*(energy(x,5)-energy(u,2))
            self.assertEqual(gaps[0]*gaps[1],times(x,star(x))[0]*raw)
            direct,swapped=star(h)==k,star(m)==n
            self.assertEqual((direct,swapped),tuple(z==0 for z in gaps))
            self.assertEqual((direct,swapped),(a==b,a*b==1))
            self.assertEqual((direct,swapped),(times(y,star(u))==times(star(x),v),
                                               times(y,v)==times(star(x),star(u))))
            self.assertEqual(direct or swapped,energy(x,5)==energy(u,2))
            self.assertEqual(direct and swapped,energy(x,5)==energy(u,2)==2)
            cases.add((direct,swapped))
        self.assertEqual(cases,set(product((False,True),repeat=2)))
        self.assertFalse(examples)
        for eps,z in product((1,-1),(0,1,1j,-1j,3-1j,1+3j)):
            top,bot=value((z,1),eps)
            self.assertNotEqual(bot,0)
            self.assertEqual(top,bot*z.conjugate())

    def test_signed_ten_arbitrary_positive_norms(self):
        # For N(u)=U, N(x)=X there are always real positive root splits
        # with these masses. Work with the masses to keep the test exact.
        signs=set()
        for U,X in product((Fraction(i,j) for i in range(1,10) for j in range(1,6)),repeat=2):
            V,Y=4/U,25/X
            mixed=X*V-10
            unmixed=X*U-10
            # Evaluate the original pole polynomial directly.
            pu=U+V-4
            px=X+Y-10
            raw=px*(U+V)-pu*(X+Y)
            self.assertEqual(mixed*unmixed,X*raw)
            self.assertEqual(raw==0,mixed==0 or unmixed==0)
            self.assertEqual(mixed==unmixed==0,(U,X)==(2,5))
            signs.add((raw>0)-(raw<0))
        self.assertEqual(signs,{-1,0,1})

    def test_bisector_vs_contact(self):
        # r_n = n / N(u_n) is also the squared norm of the action p_n/u_n.
        # A positive rational r gives the projective point (r,1,0).
        def minimum(r):
            return (r-1)**2/(2*(1+r*r))
        def label(r):
            return (1+r+1/r)**3
        def bisector(x,y):
            return (x-1)**2*(1+y*y)-(y-1)**2*(1+x*x)
        outcomes = set()
        for u,v in product(range(1,10),repeat=2):
            x,y = Fraction(u,v),Fraction(v,4)
            direct,exchanged = x==y,x*y==1
            t,s = minimum(y),minimum(x)
            self.assertEqual(bisector(x,y),2*(1+x*x)*(1+y*y)*(s-t))
            self.assertEqual(bisector(x,y)==0,direct or exchanged)
            self.assertEqual(t==s==0,direct and exchanged)
            self.assertEqual(label(x)==label(y)==label(x*y),direct and exchanged)
            outcomes.add((direct,exchanged))
        self.assertEqual(outcomes,set(product((False,True),repeat=2)))
        r = Fraction(8,9)
        self.assertEqual(minimum(r),minimum(1/r))
        self.assertEqual(minimum(r),Fraction(1,290))
        self.assertEqual(label(r),label(1/r))
        self.assertNotEqual(label(r),label(1))
        self.assertNotEqual(label(r),label(r*r))

    def test_signed_energy_bisector(self):
        # Work in the original root representatives, before changing
        # projective scale. The common coefficient has already cancelled.
        def split(n, k):
            # k=N(u), N(v)=n²/k, and uv=n.
            mass = k+n*n/k
            mixed = mass-2*n
            return mass,mixed,mass/n
        signs = set()
        for n,m in ((2,5),(5,2),(2,2),(5,13)):
            for i,j in product(range(1,17),repeat=2):
                x,a,t = split(n,Fraction(i,3))
                y,b,s = split(m,Fraction(j,2))
                value = b*x-a*y
                self.assertEqual(value,2*n*m*(s-t))
                self.assertEqual(value>=0,s>=t)
                self.assertEqual(value<=0,s<=t)
                if (n,m)==(2,5):
                    self.assertEqual(value,20*(s-t))
                    signs.add((value>0,value<0))
        self.assertEqual(signs,{(True,False),(False,True),(False,False)})

    def test_two_five_no_cancellation(self):
        # In the analytic specialization A=2^q, B=5^q, q=|2 Re s-1|.
        # Only the ordering 1<A<B (or A=B=1) enters the factorization.
        total = Fraction(0)
        for i in (0,1,2,0,3,0,0):
            A,B = 1+Fraction(i,7),1+Fraction(i,3)
            weight = Fraction(1,1+i*i)
            excess = weight*((B+1/B)-(A+1/A))
            self.assertEqual(excess,weight*(B-A)*(1-1/(A*B)))
            self.assertEqual(excess==0,i==0)
            self.assertGreaterEqual(total+excess,total)
            total += excess
        self.assertGreater(total,0)

    def test_joint_readings(self):
        # A and C are squared norms of two Gaussian rational multipliers.
        # Using their inverses fills the other two positions of the square.
        values = {Fraction(i*i+j*j,k*k) for i,j,k in product(range(4),range(4),range(1,5))
                  if i or j}
        def read(a):
            return a+1/a
        def label(s):
            return (1+s)**3
        cases = set()
        for a,c in product(values,repeat=2):
            s,t,u,v = map(read,(a,c,a*c,a/c))
            self.assertEqual(s*t,u+v)
            self.assertEqual(label(s)==label(t),a*c==1 or a==c)
            self.assertEqual(label(u)==label(v),a==1 or c==1)
            self.assertEqual(label(s)==label(t)==label(u),a==c==1)
            self.assertEqual(label(s)==label(t)==label(v),a==c==1)
            self.assertEqual((u-2)+(v-2),2*(s-2)+2*(t-2)+(s-2)*(t-2))
            cases.add((s==t,u==v))
        self.assertEqual(cases,set(product((False,True),repeat=2)))

    def test_mixed_contact_and_fixed_coefficients(self):
        # Exact Gaussian rationals, using one representative of each norm.
        def star(z):
            return z[0],-z[1]
        def sub(z,w):
            return z[0]-w[0],z[1]-w[1]
        def mul(z,w):
            return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
        def div(z,w):
            n = mul(w,star(w))[0]
            return tuple(Fraction(t,n) for t in mul(z,star(w)))
        def action(p,A,B):
            return mul(p,div(sub(A,B),A))
        def reflect(p,A,B):
            # Removed fraction d maps to 1/(N(p) conjugate(d)).
            d = div(sub(A,B),A)
            return sub(A,div(A,mul(mul(p,star(p)),star(d))))
        vals = list(product(range(-2,3),repeat=2))
        one = (1,0)
        for p,A,B in product([(1,1),(2,1),(1,3)],[(1,0),(2,-1)],vals):
            if A == B:
                continue
            C = reflect(p,A,B)
            a,b = action(p,A,B),action(p,A,C)
            self.assertEqual(mul(a,star(b)),one)
            self.assertEqual(reflect(p,A,C),B)
            self.assertEqual(B==C,mul(a,star(a))==one)
            for E in vals:
                self.assertEqual(mul(a,star(action(p,A,E)))==one,E==C)

    def test_three_incident_images(self):
        # Pairing r transports to N(a)r. Include nonincident preimages.
        norms = [Fraction(n,d) for n in range(1,6) for d in range(1,6)]
        for a,c in product(norms,repeat=2):
            for r in (-1/a,-1/c,-1/(a*c),-1,0,1):
                images = a*r,c*r,a*c*r
                self.assertEqual(images==(-1,-1,-1),a==c==1 and r==-1)
                self.assertEqual(a+1/a==c+1/c==a*c+1/(a*c),
                                 all(-n==-1 for n in (a,c,a*c)))

    def test_joint_read_examples(self):
        # p=1+i, c=1/p. Their product is a unit, neither factor is.
        def read(a):
            return a+1/a
        p = Fraction(2)
        self.assertEqual(read(p),read(1/p))
        self.assertEqual(read(p),Fraction(5,2))
        self.assertNotEqual(read(p),read(p*(1/p)))
        # Even the strict strip size inequalities do not suffice.
        # u2=3/2, v2=4/3, u5=(9-3i)/4, v5=2+2i/3.
        for n,x,y in ((2,Fraction(9,4),Fraction(16,9)),
                      (5,Fraction(90,16),Fraction(40,9))):
            self.assertTrue(1<x<n*n and 1<y<n*n)
            self.assertEqual(x*y,n*n)
            self.assertEqual((x+y)/n-2,Fraction(1,72))
            self.assertEqual(n/x,Fraction(8,9))
        a = Fraction(8,9)
        self.assertNotEqual(read(a*a),read(a))

    def test_joint_deletion_intersection(self):
        roots = [Fraction(i,j) for i in (-3,-1,1,2,3) for j in (1,2)]
        for u,v,A in product(roots,roots,roots):
            B,C = A-A/u,A-A/v
            E = B-B/v
            self.assertEqual(E,C-C/u)
            self.assertEqual(A*E,B*C)
            j = A+E-B-C
            self.assertEqual(u*v*j,A)
            F = A-j
            self.assertEqual(F,A*(1-1/(u*v)))
            # Multipliers read from first differences, including B=0 or C=0.
            a,c,g = 2*((A-B)/A)**2,5*((A-C)/A)**2,10*((A-F)/A)**2
            self.assertEqual(a*c,g)
            self.assertEqual(a+1/a,(u*u+(2/u)**2)/2)
            self.assertEqual(c+1/c,(v*v+(5/v)**2)/5)
            self.assertEqual(g+1/g,((u*v)**2+(10/(u*v))**2)/10)
        # Deleting both primes and removing multiples of the product differ.
        self.assertNotEqual((1-Fraction(1,2))*(1-Fraction(1,5)),1-Fraction(1,10))

    def test_two_five_reality(self):
        axis = [complex(a,b) for a,b in product(range(-4,5),repeat=2)]
        for A,B in product(axis,repeat=2):
            z,t = A-3,B-6
            S,T = A+B,A*B-7
            paired = S.imag == T.imag == 0
            fixed = z.imag == t.imag == 0
            self.assertEqual(paired, fixed or A.conjugate() == B)
            self.assertEqual(fixed, S.imag == (5*A+2*B).imag == 0)
            # The extraneous exchange is possible for arbitrary local inputs.
            if paired and not fixed:
                self.assertEqual(A.real,B.real)
                self.assertEqual(A.imag,-B.imag)
        for a,b in product(range(1,21),repeat=2):
            self.assertNotEqual(2**a,5**b)

    def test_trace_bands(self):
        for d in range(1, 6):
            for path in product(NORMS, repeat=d):
                trace = transfer(path)[1]
                self.assertEqual(trace[-1], 1)
                self.assertEqual(trace[0], 1+prod(path))
                for y in range(8):
                    if all(n < (y-1)**2 or n > (y+1)**2 for n in path):
                        self.assertNotEqual(evaluate(trace,-y*y), 0)
        # Eigenvalues at the local substitution are a and n/a.
        for n in NORMS:
            for a in (Fraction(1,2), Fraction(2), Fraction(7,3)):
                u = n/a
                z = a+u-n-1
                for k in range(1,9):
                    self.assertEqual(evaluate(transfer((n,)*k)[1],z), a**k+u**k)

    def test_local_shift_and_mixed_gap(self):
        # Gaussian integer roots (a,b) stand for a+ib. Compare the cell
        # recurrence, the companion product and the paired root products.
        def local(a, b):
            n = a*a + b*b
            z = -((a-1)**2 + b*b)
            self.assertEqual(n + 1 + z, 2*a)
            self.assertEqual(n - 2*a + 1, -z)  # n D_n(1/n,z)
            for x in range(-3, 4):
                self.assertEqual((1-x)*(1-n*x)-z*x, (1-a*x)**2 + (b*x)**2)
            return n, z

        def path(n, z, m, t):
            u = h = 1
            for norm, shift in [(n, z), (m, t)]:
                h += shift*u
                u = norm*u + h
            return u

        roots = [(a, b) for a,b in product(range(-4,5),repeat=2) if a*a + b*b in NORMS]
        for (a,b),(c,d) in product(roots,repeat=2):
            n,z = local(a,b)
            m,t = local(c,d)
            trace = (n+1+z)*(m+1+t) - n - m
            self.assertEqual(path(n,z,m,t), trace + m)
            self.assertEqual(path(m,t,n,z), trace + n)
            gap = 2*(a*c-b*d) - trace
            self.assertEqual(gap, (a-c)**2 + (b-d)**2)
            self.assertEqual(gap == 0, (a,b) == (c,d))
            if n != m:
                self.assertGreater(gap, 0)

    def test_doubled_word(self):
        for d in range(1, 6):
            for path in product(NORMS, repeat=d):
                tail = path[1:]
                self.assertEqual(continuant(tail+path),
                                 mul(continuant(tail), transfer(path)[1]), path)

    def test_coupled_factor(self):
        # Scale D by n^(2s) to certify opposite signs using integers.
        def scaled(n, s):
            power = n**s
            return (power - 1)*(power - n) - (2*s - 1)**2 * power

        self.assertLess(scaled(2, 7), 0)
        self.assertGreater(scaled(2, 8), 0)
        for n in NORMS:
            for s in range(1, 10):
                self.assertEqual(scaled(n, s), n**(2*s) + n - (1+n+(2*s-1)**2)*n**s)

    def test_core_at_minus_one(self):
        # Coefficients of E_N - E_N sum X/(1-nX) + sum X.
        labels = (2, 5, 5, 9)
        for powers in product(range(4), repeat=len(labels)):
            path = tuple(n for n, k in zip(labels, powers) for _ in range(k))
            norm = prod(path)
            mixed = sum(k*(norm//n) for k, n in zip(powers, labels) if k)
            self.assertEqual(minus_one(core(path)[0]), norm - mixed + int(len(path) == 1))

    def test_cyclic_run_coefficients(self):
        for d in range(1, 10):
            for slots in product((0, 1), repeat=d):
                missing = d - sum(slots)
                runs = sum(a > b for a, b in zip(slots, slots[1:] + slots[:1]))
                coeff = selector_trace(slots)
                self.assertEqual(coeff, (0,) * runs + w_power(missing - runs), slots)
                if 0 < missing < d:
                    bound = (0,) + w_power(missing - 1)
                    self.assertTrue(all(a <= b for a, b in zip(coeff, bound)), slots)
                    self.assertEqual(coeff == bound, runs == 1, slots)
                    # Group this subset's labels contiguously to attain its own bound.
                    order = sorted(range(d), key=slots.__getitem__)
                    self.assertEqual(selector_trace(slots[i] for i in order), bound, slots)

    def test_symmetric_core(self):
        self.assertEqual(core(()), (ONE, ONE, ZERO, ZERO, ONE))
        for d in range(1, 9):
            for path in combinations_with_replacement(NORMS, d):
                t, p, h, v, w = core(path)
                es = elementary(path)
                expected = w_power(d)
                for k in range(1, d):
                    expected = add(expected, mul((0, es[k]), w_power(d-1-k)))
                self.assertEqual(t, add(expected, (es[d],)), path)
                self.assertEqual((v, w), (w_power(d-1), w_power(d)))
                self.assertEqual(p, add(mul((1, 1), h), (es[d],)))
                self.assertEqual(mul((1, 1), t), add(mul(Z, p), add(w, (es[d],))))
                self.assertEqual(t[0], es[d] + 1)
                self.assertEqual(minus_one(t), es[d] - (es[d-1] if d > 1 else 0))

    def test_every_last_prime(self):
        for d in range(2, 9):
            for path in combinations_with_replacement(NORMS, d):
                state = core(path)
                for i, n in enumerate(path):
                    rest = path[:i] + path[i+1:]
                    self.assertEqual(core(rest + (n,)), state)
                    correction = add(mul((n,), w_power(d-2)), (prod(rest),))
                    self.assertEqual(add(state[0], correction), mul((n+1, 1), core(rest)[0]))

    def test_trace_vs_core(self):
        for d in range(1, 5):
            for path in product(NORMS, repeat=d):
                trace = transfer(path)[1]
                if d == 4:
                    a, b, c, f = path
                    trace = add(trace, mul(Z, (a*c + b*f,)))
                self.assertEqual(trace, core(path)[0], path)

    def test_matching_weights(self):
        cases = [path for d in range(1, 6) for path in combinations_with_replacement(NORMS, d)]
        for path in cases + [NORMS + (2, 5), NORMS + (5, 5, 9)]:
            amplitude = trace = ZERO
            for order in permutations(path):  # Keep labelled multiplicities.
                a, _, _, f = companion(order)
                amplitude, trace = add(amplitude, a), add(trace, add(a, f))
            self.assertEqual(amplitude, weighted_sum(path, False), path)
            self.assertEqual(trace, weighted_sum(path, True), path)

    def test_channel_inclusion_exclusion(self):
        # Positions label prime classes. The two norm-five classes are distinct.
        norms = (2, 5, 5, 9)
        channels, states, at_25 = {}, {}, []
        for powers in product(range(4), repeat=len(norms)):
            path = tuple(n for n, k in zip(norms, powers) for _ in range(k))
            states[powers] = core(path)
            t, p, _, _, w = states[powers]
            channels[powers] = (p, w, (prod(path),))
            if not path:
                continue
            support = [j for j, k in enumerate(powers) if k]
            total = [ZERO] * 3
            core_total = ZERO
            for r in range(1, len(support) + 1):
                for subset in combinations(support, r):
                    divisor = tuple(int(j in subset) for j in range(len(norms)))
                    rest = tuple(k - a for k, a in zip(powers, divisor))
                    # Each nonempty block uses only the two smaller channel
                    # records or, for an empty quotient, the prime factors.
                    _, pa, ha, va, _ = states[divisor]
                    _, pb, hb, _, wb = states[rest]
                    h_ab = add(mul(ha, pb), mul(channels[divisor][2], hb))
                    split = add(add(mul(pa, pb), mul((-1,), h_ab)), mul(va, wb))
                    self.assertEqual(split, t)
                    core_total = add(core_total, mul(((-1)**(r+1),), split))
                    for i, (a, b) in enumerate(zip(channels[divisor], channels[rest])):
                        term = mul(a, b)
                        self.assertEqual(term, channels[powers][i])
                        total[i] = add(total[i], mul(((-1)**(r+1),), term))
            self.assertEqual(core_total, t, powers)
            self.assertEqual(tuple(total), channels[powers], powers)
            if prod(path) == 25:
                self.assertEqual(t, (26, 12, 1))
                at_25.append(len(support))
        self.assertEqual(sorted(at_25), [1, 1, 2])

    def test_cut_inversion(self):
        # A matching contributes only if it contains every possible cut.
        for d in range(2, 8):
            path = (NORMS * 2)[:d]
            result = ZERO
            for bits in product((0, 1), repeat=d-1):
                cuts = [0] + [i+1 for i, bit in enumerate(bits) if bit] + [d]
                term = ((-1)**sum(bits),)
                for a, b in zip(cuts, cuts[1:]):
                    term = mul(term, continuant(path[a:b]))
                result = add(result, term)
            self.assertEqual(result, (-path[0],) if d == 2 else ZERO)

    def test_transfer_and_determinant(self):
        for length in range(5):
            for path in product(NORMS, repeat=length):
                amplitude, _, det = transfer(path)
                self.assertEqual(amplitude, continuant(path), path)
                self.assertEqual(det, (prod(path),), path)
        path = NORMS * 8
        self.assertEqual(transfer(path)[0], continuant(path))

    def test_companion_coordinates_and_interior(self):
        for length in range(6):
            for path in product(NORMS, repeat=length):
                amplitude, trace, det = transfer(path)
                a, b, c, d = companion(path)
                self.assertEqual((a, add(a, d), add(mul(a, d), mul((-1,), mul(b, c)))),
                                 (amplitude, trace, det))
                self.assertEqual(trace[0], prod(path)+1)
                self.assertEqual(add(a, mul((-1,), c))[0], 1)
                if length:
                    self.assertEqual(c, mul((path[-1],),continuant(path[:-1])))
                    self.assertEqual(add(b, mul((-1,), d))[0], -1)
                if length >= 2:
                    self.assertEqual(amplitude,add(trace,mul((path[-1],),continuant(path[1:-1]))))

    def test_diamond(self):
        for n, m in permutations(NORMS, 2):
            amplitude, trace, _ = transfer((n, m))
            self.assertEqual(trace, (n*m + 1, n + m + 2, 1))
            self.assertEqual(amplitude, add(trace, (m,)))
            self.assertEqual(minus_one(amplitude), n*(m - 1))
            self.assertEqual(minus_one(amplitude) - minus_one(transfer((m, n))[0]), m - n)

    def test_cube(self):
        for n, m, l in permutations(NORMS, 3):
            amplitude, trace, _ = transfer((n, m, l))
            total = n + m + l
            self.assertEqual(trace, (n*m*l + 1, n*m + n*l + m*l + total + 3, total + 3, 1))
            self.assertEqual(amplitude, add(trace, (l*(m + 1), l)))
            self.assertEqual(minus_one(amplitude), n*m*l - n*l - n*m)
            # Swapping the last two factors changes U by (l-m)(1+z).
            swapped = transfer((n, l, m))[0]
            self.assertEqual(amplitude, add(swapped, (l - m, l - m)))
            self.assertEqual(minus_one(amplitude), minus_one(swapped))

    def test_six_order_sum(self):
        # Count labelled permutations, even if distinct labels have equal norms.
        for n,m,k in product(NORMS, repeat=3):
            path = (n,m,k)
            trace = transfer(path)[1]
            independent = mul(mul((n+1,1),(m+1,1)),(k+1,1))
            total = ZERO
            for order in permutations(path):
                amplitude, t, _ = transfer(order)
                self.assertEqual(t,trace)
                total = add(total,amplitude)
            self.assertEqual(total,add(mul((4,),trace),mul((2,),independent)))

    def test_four_step_trace(self):
        traces = {p: transfer(p)[1] for p in permutations(NORMS)}
        self.assertEqual(len(set(traces.values())), 3)
        self.assertEqual(traces[NORMS], add(traces[2, 9, 5, 13], (0, 44)))

    def test_gaussian_ideals(self):
        # One generator per unit orbit. Conjugate generators can give distinct ideals.
        for norm, count in ((25, 3), (65, 4)):
            box = range(-isqrt(norm), isqrt(norm) + 1)
            points = {(a, b) for a, b in product(box, repeat=2) if a*a + b*b == norm}
            reps = {max((a, b), (-b, a), (-a, -b), (b, -a)) for a, b in points}
            self.assertEqual((len(points), len(reps)), (4*count, count))


if __name__ == "__main__":
    unittest.main()
