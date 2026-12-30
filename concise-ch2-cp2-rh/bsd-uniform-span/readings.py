"""Finite signed grid and jump checks on y²=x³−4x+1.

The two starting points are examples only. No test of freedom, independence,
or fading is made here. Lean receives no data from this program.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import isqrt, lcm

A, B = -4, 1
MASK = 6 * (4*A**3 + 27*B**2)**2
P = F(1, 4), F(1, 8)
Q = F(-7, 4), F(13, 8)


def opposite(pair):
    x, y = pair
    return x, -y


def third(left, right):
    """Third point ON the line, retaining the ordinate sign of BCuChord."""
    (x, y), (u, v) = left, right
    slope = (3*x*x + A)/(2*y) if left == right else (v-y)/(u-x)
    intercept = y - slope*x
    z = slope*slope - x - u
    assert slope*u + intercept == v
    return z, slope*z + intercept


OLD = (Q, opposite(Q))
CENTERS = (P, third(P, P))


def marks(a, k):
    """Keep a signed old points and copy them through k opposite centers."""
    if not (0 <= a <= len(OLD) and 0 <= k <= len(CENTERS)):
        raise ValueError("Invalid prefix")
    old = OLD[:a]
    result = list(old)
    for center in CENTERS[:k]:
        result.append(center)
        for entry in old:
            copy = third(opposite(center), entry)
            assert third(entry, copy) == opposite(center)
            result.append(copy)
    assert len(set(result)) == len(result) == (a+1)*(k+1)-1
    for x, y in result:
        assert y*y == x**3 + A*x + B and x.denominator % 2 == 0
    return tuple(result)


def radius(points):
    """BCeIn uses one clearing per pair. Include the equation coefficients."""
    r = max(abs(A), abs(B))
    for x, y in points:
        d = lcm(x.denominator, y.denominator)
        r = max(r, d, abs(int(d*x)), abs(int(d*y)))
    return r


def threshold(r):
    """BCeWide holds at every prime strictly above this bound."""
    return max(r, 2*r*r, 2*(r**3+r**4))


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p)+1))


def cell(point, p):
    x, y = point

    def residue(z):
        return z.numerator * pow(z.denominator, -1, p) % p

    return 1 + residue(x) + p*residue(y)


def grid(p):
    """Enumerate the original affine cells by grouping equal ordinate squares."""
    roots = {}
    for y in range(p):
        roots.setdefault(y*y % p, []).append(y)
    return {1+x+p*y for x in range(p)
            for y in roots.get((x**3 + A*x + B) % p, ())}


def count(p):
    """Independent projective count by counting roots at each abscissa."""
    squares = {y*y % p for y in range(p)}
    total = 1
    for x in range(p):
        value = (x**3 + A*x + B) % p
        total += 1 if value == 0 else 2*int(value in squares)
    return total


@lru_cache(None)
def jumps(limit, depth):
    """Compute BUCoeff through limit, then read actual double differences."""
    row = [0]+[1]*limit
    for p in range(2, limit+1):
        if not prime(p):
            continue
        if MASK % p == 0:
            for n in range(p, limit+1, p):
                row[n] = 0
            continue
        label = p + 1 - count(p)
        prev, value = 1, label
        power = p
        while power <= limit:
            for n in range(power, limit+1, power):
                if (n//power) % p:
                    row[n] *= value
            prev, value = value, label*value-p*prev
            power *= p
    result = []
    for i in range(depth+1):
        total = tuple(accumulate(accumulate(row)))
        result.append(total[-1] - 2*total[-2] + total[-3])
        if i < depth:
            after = [0]*(limit+1)
            for d in range(1, limit+1):
                for n in range(d, limit+1, d):
                    after[n] += row[d]
            row = after
    return tuple(result)


def check(a, k, p, depth=4):
    assert prime(p) and MASK % p and depth >= 0
    points = marks(a, k)
    hits = grid(p)
    assert len(hits)+1 == count(p)
    codes = {cell(point, p) for point in points}
    assert len(codes) == len(points) and codes <= hits
    remaining = hits - codes
    assert sum(remaining)+sum(codes) == sum(hits)
    readings = jumps(p, depth)
    for i, jump in enumerate(readings):
        assert len(remaining) + (a+1)*(k+1)-1 + jump == p+i
    return len(hits), len(remaining), readings, p > threshold(radius(points))


if __name__ == "__main__":
    print("y²=x³−4x+1. Old signed pair Q=(−7/4,13/8) and its opposite.")
    print("Centers P=(1/4,1/8) and its tangent output.")
    print("For directly checked grids, p, old, centers, marks, affine, left, jumps at depths 0 to 4")
    for p in (17, 37, 101):
        for a in range(3):
            for k in range(3):
                hits, left, row, wide = check(a, k, p)
                assert not wide
                if p == 17 or (a, k) == (2, 2):
                    print(p, a, k, hits-left, hits, left, row)
    r = radius(marks(2, 2))
    print("Full eight-mark box radius", r, "with BCeWide for primes above", threshold(r))
    hits, left, row, wide = check(0, 1, 9221)
    assert wide and radius(marks(0, 1)) == 8
    print("BCeWide singleton at p=9221, radius 8, affine, left, jumps", hits, left, row)
    print("No inference of independence, freedom or fading.")
