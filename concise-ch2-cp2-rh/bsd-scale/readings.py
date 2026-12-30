"""Finite checks with the existing signed rows. No values enter Lean."""
from fractions import Fraction
from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
error, mask, row = (base[key] for key in ("error", "omitted", "coefficients"))


def probe(a, b, h, v, d, aa, bb):
    return [d * error(a, b, x, y) == error(aa, bb, h*x, v*y)
            for x, y in ((0, 0), (0, 1), (1, 0), (2, 0))]


def verify(a, b, r):
    aa, bb = r**4*a, r**6*b
    assert all(probe(a, b, r*r, r**3, r**6, aa, bb))
    assert mask(aa, bb) == r**24 * mask(a, b)
    for p in base["PRIMES"]:
        if p > 37:
            break
        if r % p:
            original = {(r*r*x % p, r**3*y % p) for x in range(p) for y in range(p)
                        if error(a, b, x, y) % p == 0}
            image = {(x, y) for x in range(p) for y in range(p)
                     if error(aa, bb, x, y) % p == 0}
            assert original == image
    assert row(aa, bb) == tuple(c if gcd(i, r) == 1 else 0
                                for i, c in enumerate(row(a, b)))
    return aa, bb


def totals(a, b, n):
    values = list(row(a, b)[:n+1])
    for _ in range(4):
        yield list(accumulate(accumulate(values)))
        values = [0] + [sum(values[i] for i in range(1, j+1) if j % i == 0)
                        for j in range(1, n+1)]


def sample(n):
    r = lcm(*range(1, n+1))
    aa, bb = verify(0, 8, r)
    assert error(aa, bb, -7*Fraction(r*r, 4), 13*Fraction(r**3, 8)) == 0
    _, old, *_ = totals(0, 8, n)
    zero, first, second, third = totals(aa, bb, n)
    for i in range(1, n+1):
        assert zero[i] == i and 2*first[i] == i*i+i
        assert third[i] >= second[i] >= first[i]
    return n, r, n*n, 2*old[n], 2*first[n], 2*second[n], 2*third[n]


if __name__ == "__main__":
    print("Starting equation y² = x³ + 8")
    print("n  r  n²  2T₁(original)  2T₁(scaled)  2T₂(scaled)  2T₃(scaled)")
    for end in (5, 7, 10, 15, 20, 30, 50):
        print(*sample(end))
