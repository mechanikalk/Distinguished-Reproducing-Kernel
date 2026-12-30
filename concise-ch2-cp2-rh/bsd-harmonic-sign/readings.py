"""Exact finite arithmetic checks only. These values never enter Lean."""

from fractions import Fraction
from itertools import accumulate
from math import gcd, isqrt, lcm
from pathlib import Path
from runpy import run_path

source = run_path(str(Path(__file__).resolve().parents[1] / "bsd-uniform-loss/readings.py"))
value = source["value"]
limit = 256


def double(row):
    return list(accumulate(accumulate(row)))


def next_row(row):
    result = [0]*len(row)
    for d, u in enumerate(row[1:], 1):
        for j in range(d, len(row), d):
            result[j] += u
    return result


def check(row):
    """Compare consecutive layers, signed area and both reciprocal totals."""
    total = double(row)
    later = double(next_row(row))
    reciprocal = double([0]+[Fraction(v, i) for i, v in enumerate(row[1:], 1)])
    absolute = double([0]+[Fraction(abs(v), i) for i, v in enumerate(row[1:], 1)])
    area = bound = Fraction(0)
    clearing = 1
    for n in range(1, len(row)):
        area += Fraction(total[n], n*(n+1)*(n+2))
        bound = max(bound, Fraction(48*abs(total[n]), n*n), Fraction(12*abs(later[n]), n*n))
        assert abs(area) <= bound
        assert (n+2)*reciprocal[n] == 2*(n+1)*(n+2)*area + total[n]
        clearing = lcm(clearing, n)
        if n in (1, 2, 7, 32, 97, limit):
            for unit in (clearing, 13*clearing):
                terms = [(n+1-d)*v*(unit//d) for d, v in enumerate(row[1:n+1], 1)]
                assert sum(terms) == unit*reciprocal[n]
                assert sum(map(abs, terms)) == unit*absolute[n]
                pos = sum(v for v in terms if v > 0)
                neg = -sum(v for v in terms if v < 0)
                assert pos + neg > 0
                assert Fraction(abs(pos-neg), pos+neg) == abs(reciprocal[n])/absolute[n]
    return abs(reciprocal[-1])/absolute[-1]


def square(a):
    return a >= 0 and isqrt(a)**2 == a


def roots(a, b):
    """Check the abscissa test with reduced and nonreduced denominators."""
    tested = 0
    for d in range(1, 11):
        for j in range(-25, 26):
            x = Fraction(j, d)
            u = x**3 + a*x + b
            live = square(u.numerator) and square(u.denominator)
            for mult in (1, 7):
                v = mult*d**3
                assert (v*u).denominator == 1
                test = v*int(v*u)
                assert square(test) == live
                if live:
                    y = Fraction(isqrt(test), v)
                    assert y*y == u and (-y)*(-y) == u
                tested += 1
    return tested


if __name__ == "__main__":
    n = rows = 0
    print("Finite |signed|/absolute ratios at", limit, "for i = 0, 1, 2, 3, 4")
    for a, b in source["curves"]:
        n += roots(a, b)
        for t in (1, 30):
            ratios = []
            for i in range(5):
                original = [0]+[value(a, b, i, j) for j in range(1, limit+1)]
                assert next_row(original)[1:] == [value(a, b, i+1, j) for j in range(1, limit+1)]
                row = [x if gcd(j, t) == 1 else 0 for j, x in enumerate(original)]
                ratios.append(f"{float(check(row)):.5f}")
                rows += 1
            print((a, b), "t =", t, *ratios)
    print(n, "rational square checks and", rows*limit, "prefixes checked exactly.")
    print("No inference of independence, freedom or fading from finite data.")
