"""Finite checks on the unchanged coefficient and its ordinary divisor sums.

All numbers come from the earlier grid reader. None are inputs to Lean.
"""
from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

BASE = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
LIMIT = BASE["LIMIT"]


def totals(row):
    return list(accumulate(accumulate(row)))


def stride(values, n, m):
    q, r = divmod(n, m)
    assert q > 0
    return (m - r - 1) * values[q-1] + (r + 1) * values[q]


def band(values, terms, n, k, c, t):
    """Use the actual interpolation endpoints, without maximizing their weights."""
    cut = lcm(*range(1, t + 1))
    excess = 0
    high = False
    for m in range(2, n + 1):
        if gcd(m, cut) != 1:
            continue
        excess += k * terms[m]
        q = n // m
        j = q.bit_length() - 1
        p = 1 << j
        for a in (q - 1, q):
            assert p <= a + 1 and a <= 2*p and m*a <= n
            if (j + 2)*(j + 3)*k*values[a] > c*p*a:
                assert a > 0
                high = True
    assert 2*excess <= n*n or high
    if 2*excess > n*n:
        return "forced"
    return "also high" if high else "bounded"


def lower(values, terms, n, a, sign):
    """Check the head and the loss on the tail separately, with finite thresholds."""
    h = min(sign*v for v in values[a:n+1]) // 2
    if h <= 0:
        return False
    c = max([0] + [-(sign*values[i] // i) for i in range(1, a+1)])
    x = n // (2*a)
    assert x >= 1 and 2*a*x <= n <= 4*a*x
    assert all(sign*terms[m] >= 2*m*h for m in range(1, x+1))
    assert all(sign*terms[m] >= -c*n for m in range(x+1, n+1))
    head = sign * sum(terms[:x+1])
    assert h*x*x <= head <= sign*sum(terms) + c*n*n
    return True


def check():
    counts = {"forced": 0, "also high": 0, "bounded": 0}
    cuts = ((1, 1), (3, 30))
    for c, t in cuts:
        hits = 0
        for i in range(1, LIMIT + 1):
            hits += gcd(i, t) == 1
            assert i < t or c*hits <= i
    scans = heads = 0
    for ab, fixed in BASE["SAMPLES"].items():
        layers = list(BASE["layers"](*ab))
        sums = [totals(row) for row in layers]
        assert tuple(row[LIMIT] for row in sums) == fixed
        for i, (values, after) in enumerate(zip(sums, sums[1:])):
            for n in (31, 61, 137, 256, 511, 713, 1000):
                terms = [0] + [stride(values, n, m) for m in range(1, n+1)]
                assert sum(terms) == after[n]
                for m in range(1, n+1):
                    assert terms[m] == sum((n+1-m*d)*layers[i][d] for d in range(1, n//m+1))
                    scans += 1
                for c, t in cuts:
                    for k in (-8, -1, 1, 8):
                        counts[band(values, terms, n, k, c, t)] += 1
                for a in (1, 3, n//8, n//2):
                    for sign in (1, -1):
                        heads += lower(values, terms, n, a, sign)
    return scans, heads, counts


def pair():
    row, upper, *_ = BASE["layers"](-1, 1)
    n, m = 1000, 300
    x, y = totals(row)[n], totals(upper)[n]
    mass = totals(map(abs, row))[n]
    assert m*abs(y) <= n*n < m*abs(x) <= mass
    return x, y, mass, m*abs(x), m*abs(y), n*n


if __name__ == "__main__":
    print("Stride identities, positive lower bounds and band outcomes")
    print(check())
    print("At n=1000, m=300 on (-1,1), T0, T1, absolute mass, m|T0|, m|T1| and square")
    print(pair())
