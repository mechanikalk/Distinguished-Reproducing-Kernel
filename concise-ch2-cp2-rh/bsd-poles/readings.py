"""Finite rational checks of line closure, tangency and the two secant signs."""

from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm


def points(A, B):
    """One sign at each abscissa in a finite box with square denominators."""
    for q in range(1, 10):
        for a in range(-8*q*q, 12*q*q+1):
            if gcd(a, q) != 1:
                continue
            s = a**3 + A*a*q**4 + B*q**6
            if s >= 0 and isqrt(s)**2 == s:
                yield Q(a, q*q), Q(isqrt(s), q**3)


def pole(k, x):
    # A whole multiplier can clear kx to an odd integer precisely in this case.
    return (k*x).numerator % 2 == 1


def third(A, B, P, R):
    x, y = P
    u, v = R
    assert y*y == x**3+A*x+B and v*v == u**3+A*u+B
    if x == u:
        if y != v or not y:
            return None
        m = (3*x*x+A)/(2*y)
    else:
        m = (v-y)/(u-x)
    b = y-m*x
    z = m*m-x-u
    t = m*z+b
    assert m*u+b == v and t*t == z**3+A*z+B
    assert x+u+z == m*m
    assert x*u+(x+u)*z+2*m*b == A
    assert x*u*z+B == b*b
    for k in (2, 4, 6, 8, 12):
        if pole(k, x) and pole(k, u):
            assert pole(k, z)
    return z, t


def tangent(A, B, P):
    x, y = P
    hit = third(A, B, P, P)
    if not y:
        assert hit is None and not pole(2, x)
    elif pole(2, x):
        z, _ = hit
        b = x.denominator
        a = x.numerator
        g = 4*b**3*y*y
        lead = 3*a*a+A*b*b
        assert g.denominator == 1 and g % 4 == 0 and lead % 2
        assert b*g*z == lead**2-2*a*g and (b*g*z) % 2 == 1
        assert pole(2*b, z) and not pole(2*b, x)
    return hit


def secants(A, B, P, R):
    x, y = P
    return tuple(third(A, B, (x, sign*y), R)[0] for sign in (1, -1))


def check():
    lines = closed = collisions = drops = vertical = 0
    example = None
    for A, B in ((-1, 1), (0, 8), (0, 1), (-1, 0), (2, 3), (-7, 10)):
        r = 12*(4*A**3+27*B**2)**2
        assert r
        odd = r // (r & -r)
        sample = list(points(A, B))
        for P in sample:
            x, y = P
            assert pole(2, x) == (x.denominator % 2 == 0)
            tangent(A, B, P)
            drops += pole(2, x)
            vertical += not y
        for P, R in combinations(sample, 2):
            (x, y), (u, v) = P, R
            roots = secants(A, B, P, R)
            lines += 2
            if pole(2, x) and pole(2, u):
                closed += 2
            if pole(2, x) or pole(2, u):
                continue
            assert y.denominator*v.denominator % 2
            d = lcm(odd, x.denominator, u.denominator)
            assert d % 2
            labels = [r - (d*t) % r for t in (x, u)]
            assert all(t.denominator == 1 and 1 <= t <= r for t in labels)
            same = labels[0] == labels[1]
            assert same == (d*(u-x) % r == 0)
            if same:
                assert any(pole(2, z) for z in roots)
                collisions += 1
            if (A, B, x, y, u, v) == (-1, 1, 1, 1, 5, 11):
                assert same and (r, d, roots) == (6348, 1587, (Q(1, 4), 3))
                example = tuple(map(str, roots))

    P = (Q(1), Q(3))
    for i in range(5):
        drops += pole(2, P[0])
        P = tangent(0, 8, P)
        if i == 0:
            assert P == (Q(-7, 4), Q(13, 8))
        b = P[0].denominator
        assert (b & -b) == 4**(i+1)

    # A horizontal tangent can repeat the input outside the pole family.
    flex = (Q(0), Q(1))
    assert tangent(0, 1, flex) == flex
    assert tangent(0, 8, (Q(-2), Q(0))) is None
    # On the curve with three zero ordinates an even clearing fakes a collision.
    ends = (Q(-1), Q(0)), (Q(1), Q(0))
    assert 96*2 % 192 == 0 and secants(-1, 0, *ends) == (0, 0)
    # Distinct points alone do not force either sign to return a pole.
    assert secants(-1, 1, (Q(0), Q(1)), (Q(1), Q(1))) == (-1, 3)
    assert example and closed and collisions and drops and vertical
    return dict(secants=lines, closed=closed, collisions=collisions,
                strict=drops, vertical=vertical, example=example)


def ratios():
    """Compare actual odd clearings against the candidate column, in both directions."""
    seeds = pairs = slots = returned = spurious = 0
    for A, B in ((-1, 1), (0, 8), (0, 1), (-1, 0), (2, 3), (-7, 10)):
        for P in points(A, B):
            x, y = P
            if not pole(2, x):
                continue
            seeds += 1
            b = x.denominator
            H = b**3*y*y
            assert H.denominator == 1 and H % 2
            assert b*H == (b*b*y)**2
            # Repeated contact stays in the span. Include both signs of
            # the secants, so the converse is also tested off this path.
            path = [P]
            for _ in range(4):
                path.append(tangent(A, B, path[-1]))
            span = list(path)
            for L, R in combinations(path[:4], 2):
                span.extend(third(A, B, (L[0], sign*L[1]), R) for sign in (1, -1))
            actual = set()
            for z, v in span:
                pairs += 1
                u = z.denominator
                c = u // (u & -u)
                J = u**3*v*v
                assert J.denominator == 1 and J % 2
                assert b*u*H*J == (b*b*y*u*u*v)**2
                for d in range(1, 258):
                    # An odd multiplier can clear b*d*z to an odd whole
                    # only if both reduced terms are odd. An even denominator
                    # would require an even multiplier as in the weaker pole test.
                    raw = b*d*z
                    if raw.numerator % 2 and raw.denominator % 2 == 0:
                        spurious += 1
                    if raw.numerator % 2 and raw.denominator % 2:
                        v0 = b*d*c*z
                        assert v0.denominator == 1 and v0 % 2
                        M = c*H*(b*d*c)**3*v*v
                        assert M.denominator == 1 and M % 2
                        root = b*y*(b*d*c)**2*v
                        assert d*M == root*root
                        actual.add(d)
            expected = {4**k*r for k in range(5) for r in range(1, 258, 2) if 4**k*r <= 257}
            assert actual == expected
            assert sorted(d for d in actual if d & (d-1) == 0) == [1, 4, 16, 64, 256]
            returned += len(actual)
            slots += 257
    assert seeds > 0
    assert spurious > 0
    return seeds, pairs, slots, returned, spurious


def moving():
    """Read the moving slice directly, checking the quotient by a separate sum."""
    from functools import lru_cache
    from math import comb
    from pathlib import Path
    from runpy import run_path
    general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
    result = {}
    for A, B in ((0, 8), (-1, 1)):
        base = general["coefficients"](A, B)

        @lru_cache(None)
        def entry(i, n):
            if i == 0:
                # Only odd cofactors through 512 are needed. Two divides the mask.
                return base[n] if n % 2 else 0
            return sum(entry(i-1, v) + (entry(i-1, n//v) if n != v*v else 0)
                       for v in range(1, isqrt(n)+1) if n % v == 0)

        P = (Q(-7, 4), Q(13, 8)) if A == 0 else (Q(1, 4), Q(7, 8))
        assert pole(2, P[0])
        for d in (1, 4, 16):
            b = P[0].denominator
            assert (b & -b) == 4*d
            for i in range(5):
                a = entry(i, d)
                assert a == (comb(i+d.bit_length()-2, i-1) if i else int(d == 1))
                for m in range(d*d, 2*d*d+1, d):
                    N = d*(m+1)-1
                    v = sum((N+1-j)*entry(i, j) for j in range(d, N+1, 2*d))
                    u = sum((m+1-j)*entry(i, j) for j in range(1, m+1, 2))
                    assert v == d*a*u
                    if i:
                        assert a > 0 and v // (d*a) == u
                        result[A, B, i, d, m] = v
                    elif d > 1:
                        assert not a and not v
            P = tangent(A, B, P)
    return len(result), max(map(abs, result.values())), result[0, 8, 1, 16, 256]


if __name__ == "__main__":
    print(check())
    print(ratios())
    print(moving())
