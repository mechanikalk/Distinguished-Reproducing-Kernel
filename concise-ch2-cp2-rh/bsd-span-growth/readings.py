"""Exact finite checks on y²=x³+8. No input to Lean or inference of a limit.

The support calculation keeps all boundary terms of a finite polynomial.
A grid reads particular signed marks. A walk also requires the span tests
over every preceding family, which these numerical checks cannot supply.
"""

from fractions import Fraction as F
from math import gcd
from pathlib import Path
from runpy import run_path

prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-square-return/readings.py"))
cells, reader = prior["cells"], prior["reader"]
divisor, totals = prior["divisor"], prior["totals"]
grid_rate = prior["prior"]["rows"]
factors, rate = grid_rate["factors"], grid_rate["rate"]


def projection(inside, primes, depth):
    """Multiply the supported polynomial by each inverse local factor."""
    coeff = {n: v for n, v in enumerate(inside) if v}
    raw = sum(F(v, n) for n, v in coeff.items())
    for p in primes:
        local = [(1, -1)] * depth
        if reader["omitted"](0, 8) % p:
            local.append((1, reader["count"](0, 8, p) - p - 1, p))
        for poly in local:
            out = {}
            for n, v in coeff.items():
                for k, c in enumerate(poly):
                    d = n * p**k
                    out[d] = out.get(d, 0) + c*v
            coeff = out
    assert {n: v for n, v in coeff.items() if v and n < len(inside)} == {1: 1}
    boundary = sum(F(v, n) for n, v in coeff.items() if n >= len(inside))
    return raw / (1 + boundary)


def add(left, right):
    """Use the tangent for doubling and the secant otherwise."""
    (x, y), (u, v) = left, right
    slope = 3*x*x/(2*y) if left == right else (v-y)/(u-x)
    z = slope*slope - x - u
    point = z, slope*(x-z)-y
    assert reader["error"](0, 8, *point) == 0
    return point


def grid_losses():
    """All centers come from one P by explicit chords and tangents."""
    P = F(-7, 4), F(13, 8)
    assert reader["error"](0, 8, *P) == 0
    Q = add(P, add(P, P))
    points = [Q]
    while len(points) < 24:
        points.append(add(Q, points[-1]))
    p, residue = 283, cells["residue"]
    hits = cells["grid"](0, 8, p)
    N = reader["count"](0, 8, p)
    assert N == 1 + len(hits) == 316 and reader["omitted"](0, 8) % p
    assert all(x.denominator % 15 == 0 for x, _ in points)
    assert len({residue(x, p) for x, _ in points}) == len(points)
    marks = [1 + residue(x, p) + p*residue(y, p) for x, y in points]
    assert set(marks) <= hits
    # Both lists use prefixes of these same signed pairs. Include infinity once.
    return [N - len(hits.difference(marks[:k])) for k in range(len(marks)+1)]


def check():
    rows = list(reader["layers"](0, 8))
    losses = grid_losses()
    print("y²=x³+8, grid prime 283, N=316. Centers 3P, 6P, …, 72P from P=(-7/4,13/8).")
    for t, expected in ((3, 2), (5, 4), (15, 8)):
        m = sum(gcd(n, t) == 1 for n in range(1, t+1))
        assert m == expected
        primes = {p for p, _ in factors(t)}
        base = rate(0, 8, 0, primes)
        support = [False] + [all(p in primes for p, _ in factors(n)) for n in range(1, len(rows[0]))]
        readings = []
        for j, (row, after) in enumerate(zip(rows, rows[1:]), 1):
            inside = [v if ok else 0 for v, ok in zip(row, support)]
            value = projection(inside, primes, j-1)
            assert value == rate(0, 8, j-1, primes) == base * F(t, m)**(j-1)
            readings.append(value)
            for i in range(len(rows)):
                assert (base * F(m*t**i, t*m**i) == value) == (i == j)
            left = divisor(inside)
            right = divisor([v-x for v, x in zip(row, inside)])
            assert all(x+y == z for x, y, z in zip(left, right, after))
            a, b = value.numerator, value.denominator
            inner = totals([0] + [b*x-a for x in left[1:]])
            outer = totals([0] + [b*y+a for y in right[1:]])
            for n, (x, y, z) in enumerate(zip(totals(left), totals(right), totals(after))):
                triangle = n*(n+1)//2
                assert inner[n] == b*x-a*triangle
                assert outer[n] == b*y+a*triangle == b*z-inner[n]
            if (t, j) == (5, 2):
                print(f"  t=5, j=2, n={n}. Residuals {inner[n]} and {outer[n]} sum to {b} × {z} = {b*z}.")
        pairs = []
        for i in (1, 2):
            if t**i <= len(losses):
                x, y = losses[t**i-1], losses[m**i-1]
                assert (x, y) == (t**i, m**i)
                assert base * F(m*x, t*y) == readings[i-1]
                pairs.append((x, y))
        print(f"t={t}, m={m}, grid losses {pairs}, supported projections j=1…4 {', '.join(map(str, readings))}.")
    print(f"Both signed residuals sum to the cleared full total at every n=0…{len(rows[0])-1}.")
    print("One span gives even the squared counts. These checks establish no walk, rank or fading.")


if __name__ == "__main__":
    check()
