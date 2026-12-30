"""Finite diagnostics on the original coefficient row. No Lean inputs."""
from fractions import Fraction
from itertools import accumulate
from math import gcd, isqrt, prod
from pathlib import Path
from runpy import run_path

scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
LIMIT, PRIMES = scans["LIMIT"], scans["PRIMES"]
totals = scans["totals"]


def charge(row, n):
    """Double the whole exponent of each prime with blank first entry."""
    d = 1
    c = n
    for p in PRIMES:
        if p > c:
            break
        if not row[p]:
            while c % p == 0:
                c //= p
                d *= p
    return c, d, n*d


def measure(A, B):
    row = scans["layers"](A, B)[0]
    mask = scans["general"]["omitted"](A, B)
    # This is a finite support check through LIMIT only.
    t = prod(p for p in PRIMES if mask % p == 0 or row[p] and row[p] % p == 0)
    s = t+1
    images = {}
    for n in range(1, LIMIT+1):
        if gcd(t, n) != 1:
            continue
        c, d, j = charge(row, n)
        assert c*d == n and j == n*d and gcd(c, d) == 1
        assert j not in images
        images[j] = n
        if j <= LIMIT:
            assert row[c] and abs(row[d*d]) == d and row[j] == row[c]*row[d*d]
            assert abs(row[j]) >= d and row[j] % d == 0

    absolute = tuple(map(abs, row))
    raw = tuple(accumulate(absolute))
    positive = totals(max(x, 0) for x in row)
    negative = totals(max(-x, 0) for x in row)
    signed = totals(row)
    size = totals(absolute)
    for n in range(LIMIT+1):
        assert positive[n] - negative[n] == signed[n]
        assert positive[n] + negative[n] == size[n]
        if 2*n <= LIMIT:
            assert size[2*n] >= n*raw[n]

    # Divide the common clearing out of both sides, using exact fractions.
    H = tuple(accumulate(Fraction(1, n) for n in range(1, LIMIT+1)))
    V = tuple(accumulate(Fraction(s*absolute[n], n) for n in range(1, LIMIT+1)))
    charged = Fraction()
    for x in range(1, isqrt(LIMIT)//s+1):
        m = (s*x)**2
        n = t*x+1
        c, d, j = charge(row, n)
        assert images[j] == n and j <= m and x*s*absolute[j] >= j
        charged += Fraction(s*absolute[j], j)
        assert H[x-1] <= charged <= V[m-1]
        if 4*m <= LIMIT:
            gain = 4*(H[2*x-1]-H[x-1])
            cost = 4*(V[4*m-1]-V[m-1])
            assert gain >= 2 and cost*m <= 4*s*raw[4*m]
            if 16*s*raw[4*m] <= 4*m:
                assert cost+1 <= gain
    return t, sum(j <= LIMIT for j in images), raw[-1], positive[-1], negative[-1], signed[-1]


if __name__ == "__main__":
    print("Finite diagnostics through", LIMIT)
    print("A B support_product images_within_limit abs_prefix pos_total neg_total signed_total")
    for A, B in scans["CURVES"]:
        print(A, B, *measure(A, B))
    row = scans["layers"](-1, 0)[0]
    print("A=-1, B=0. The support product is 6 in this finite test.")
    print("k n c d j coefficient_at_j")
    for k in range(1, 5):
        n = 6*k+1
        c, d, j = charge(row, n)
        print(k, n, c, d, j, row[j])
