"""Exact finite controls for signed pole corners. No independence is assumed."""

from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt


def third(A, B, P, R):
    """Return the third intersection, keeping the ordinate on the line."""
    x, y = P
    u, v = R
    assert y*y == x**3+A*x+B and v*v == u**3+A*u+B
    if x == u:
        assert y == v and y
        slope = (3*x*x+A)/(2*y)
    else:
        slope = (v-y)/(u-x)
    z = slope*slope-x-u
    t = y+slope*(z-x)
    assert t*t == z**3+A*z+B
    return z, t


def relative(A, B, P, j):
    """Exhibit the ratio 4^j on the tangent path from this very corner.

    Write x = X/q² and y = Y/q³. Keep the odd factors in q to avoid
    expensive reductions as the coordinates grow. The odd numerator
    proves that no power of two has been lost to cancellation.
    """
    x, y = P
    q = isqrt(x.denominator)
    assert q*q == x.denominator and q**3 == y.denominator and q % 2 == 0
    X, Y = x.numerator, y.numerator
    assert X % 2 and Y % 2
    b, odd = q*q, 1
    for k in range(1, j+1):
        slope_num = 3*X*X+A*q**4
        # Denominator of the slope is 2 q Y. Substitute in the line.
        U = slope_num**2-8*X*Y**2
        V = slope_num*(U-4*X*Y**2)+8*Y**4
        odd *= Y*Y
        X, Y, q = U, V, 2*q*Y
        assert Y*Y == X**3+A*X*q**4+B*q**6
        assert q*q == b*4**k*odd and odd % 2 and X % 2 and Y % 2
        if k == 1:
            assert (Q(X, q*q), Q(Y, q**3)) == third(A, B, P, P)
    return q*q//(b*odd)


def stages(A, B, choices):
    marks = ()
    for j, (x, y) in enumerate(choices, 1):
        opposite = x, -y
        assert all(u != x for u, _ in marks)
        images = tuple(third(A, B, opposite, old) for old in marks)
        assert tuple(third(A, B, opposite, image) for image in images) == marks
        marks += ((x, y),)+images
        assert len(marks) == len(set(marks)) == 2**j-1
        assert all(relative(A, B, P, j) == (len(marks)+1)**2 for P in marks)
        yield marks


@lru_cache(None)
def label(A, B, p):
    """Count signs at each abscissa independently of the grid below."""
    if 6*(4*A**3+27*B*B)**2 % p == 0:
        return 0
    squares = {y*y % p for y in range(1, p)}
    return sum(-1 if v in squares else int(v != 0)
               for v in ((x**3+A*x+B) % p for x in range(p)))


def grid(A, B, marks, p):
    if 6*(4*A**3+27*B*B)**2 % p == 0:
        return "omitted"
    if any(a.denominator % p == 0 for P in marks for a in P):
        return "denominator"
    # The remainder is the abscissa, the quotient is the ordinate.
    hits = set()
    for i in range(1, p*p+1):
        y, x = divmod(i-1, p)
        if (x**3+A*x+B-y*y) % p == 0:
            hits.add(i)
    reduced = [tuple(a.numerator*pow(a.denominator, -1, p) % p for a in P)
               for P in marks]
    cells = {1+x+p*y for x, y in reduced}
    assert cells <= hits
    N, left, a = len(hits)+1, len(hits-cells), label(A, B, p)
    assert N+a == p+1
    if len(cells) < len(marks):
        assert left+len(marks)+1 > N
        return "collision", len(cells), left
    assert left+len(marks)+1 == N
    return left, N, a, len({x for x, _ in reduced})


def faces(A, B, p, j):
    """Use proper divisor scans to read both multipliers on the same grid."""
    @lru_cache(None)
    def entry(k, n):
        if k:
            return sum(entry(k-1, d) for d in range(1, n) if n % d == 0)
        if n == 1:
            return 1
        q = next((d for d in range(2, isqrt(n)+1) if n % d == 0), n)
        if 6*(4*A**3+27*B*B)**2 % q == 0:
            return 0
        m = n//q
        return label(A, B, q)*entry(0, m)-(q*entry(0, m//q) if m % q == 0 else 0)

    t = 2**j
    assert all(entry(j, n) == 0 for n in range(1, t)) and entry(j, t) == 1
    for m in (t//2, t):
        N = p*(m+1)-1
        x = sum((m+1-d)*entry(j, d) for d in range(1, m+1) if d % p)
        y = sum((m+1-d)*sum(entry(j-1, u) for u in range(1, d+1) if d % u == 0)
                for d in range(1, m+1) if d % p)
        z = sum((N+1-d)*entry(j, d) for d in range(p, N+1, p) if d % (p*p))
        assert z == p*(label(A, B, p)*x+j*y)
        if (A, B, p, j) == (0, 8, 61, 4):
            assert (N, x, y, z) == {8: (548, 0, 1, 244), 16: (1036, 1, 28, 5978)}[m]
        if m == t//2:
            assert (x, y, z) == (0, 1, p*j)
        else:
            assert x == 1 and z//p-j*y == label(A, B, p)


def check():
    # All four inputs come from one point by tangency. Their finite
    # counts alone cannot distinguish the number of independent choices.
    path = [(Q(-7, 4), Q(13, 8))]
    for _ in range(3):
        path.append(third(0, 8, path[-1], path[-1]))
    depths = tuple(x.denominator & -x.denominator for x, _ in path)
    assert depths == (4, 16, 64, 256)
    nested = tuple(stages(0, 8, reversed(path)))
    counts = tuple((len(M), len({x for x, _ in M})) for M in nested)
    signed = nested[-1]
    assert counts[-1] == (15, 13)
    primes = (53, 61, 89)
    for p in primes:
        for j, M in enumerate(nested, 1):
            assert grid(0, 8, M, p)[0] + 2**j == p+1-label(0, 8, p)
            faces(0, 8, p, j)
    grids = {p: grid(0, 8, signed, p) for p in primes}
    assert grids == {53: (38, 54, 0, 12), 61: (60, 76, -14, 9), 89: (74, 90, 0, 13)}
    assert grid(0, 8, signed, 13) == "denominator"
    assert grid(0, 8, signed, 41) == ("collision", 13, 28)

    pair = ((Q(9, 4), Q(19, 8)), (Q(1, 4), Q(-23, 8)))
    _, mixed = stages(-7, 10, pair)
    assert mixed == pair+((Q(-39, 16), Q(227, 64)),)
    other = {p: grid(-7, 10, mixed, p) for p in (5, 7, 43, 83)}
    assert other == {5: ("collision", 2, 7), 7: (9, 13, -5, 3),
                     43: (44, 48, -4, 2), 83: "omitted"}
    for p in (7, 43):
        faces(-7, 10, p, 2)
    return dict(depths=depths, counts=counts, grids=grids, mixed=other)


if __name__ == "__main__":
    print(check())
