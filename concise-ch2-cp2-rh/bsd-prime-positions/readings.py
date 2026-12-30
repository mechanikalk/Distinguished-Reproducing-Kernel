"""Finite position checks only. The Lean proofs use no sample data."""

from fractions import Fraction
from itertools import accumulate
from pathlib import Path
from runpy import run_path

reader = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
A, B = -7, 10
OLD, NEW, OTHER = (-3, 2), (3, 4), (1, -2)
POINT = Fraction(1, 4), Fraction(23, 8)


def residue(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def grid(p):
    assert p in reader["PRIMES"] and reader["omitted"](A, B) % p
    hits = {1 + a + p*c for a in range(p) for c in range(p)
            if reader["error"](A, B, a, c) % p == 0}
    assert len(hits) + 1 == reader["count"](A, B, p)
    return hits


def positions(p, marks):
    assert all(reader["error"](A, B, x, y) == 0 for x, y in marks)
    cells = {1 + residue(x, p) + p*residue(y, p) for x, y in marks}
    assert len(cells) == len(marks)
    return cells


def compare_triples():
    # The horizontal line through OLD and the reflection of the second point
    # meets the cubic at the third. These are geometric choices only.
    hits = grid(7)
    for triple, expected in (((OLD, OTHER, (2, 2)), {19, 37, 17}),
                             ((OLD, (2, -2), (1, 2)), {19, 38, 16})):
        marks = positions(7, triple)
        assert marks == expected and marks <= hits
        left = hits - marks
        assert (len(left), sum(left)) == (9, 275)
        print(f"p=7, removed {sorted(marks)}, left {len(left)}, position sum {sum(left)}")


def observation(row, depth, p, c):
    """Check both signs at one point for each choice of the last mark."""
    x, y = POINT
    assert residue(-y, p) == c and 4*c < p
    a = residue(x, p)
    n = p*c + a
    assert n <= reader["LIMIT"]
    hits = grid(p)
    pair = positions(p, ((x, -y), (x, y)))
    assert pair == {n + 1, n + 1 + p*(p - 2*c)}
    prefix = (OLD, (2, 2), (-2, 4))[:max(0, depth - 1)]
    for last in (NEW, OTHER):
        marks = positions(p, prefix + ((last,) if depth else ()))
        left = hits - marks
        assert marks <= hits and pair <= left
        assert p - len(left) == row[p]
        for cell in pair:
            rest = left - {cell}
            assert p - len(rest) == row[p] + row[1]
            assert sum(rest) + cell == sum(left)
    # BKAt from the strided entries, independently of the unstrided total.
    return a, sum((n + 1 - p*j)*row[j] for j in range(1, n//p + 1))


def adjacent():
    # The chord through OLD and the reflection of NEW also contains OTHER.
    assert all(v == -u - 1 for u, v in (OLD, (NEW[0], -NEW[1]), OTHER))
    # The tangent at NEW meets the cubic again at (x, -y).
    x, y = POINT
    slope = Fraction(3*NEW[0]**2 + A, 2*NEW[1])
    assert x == slope**2 - 2*NEW[0] and -y == NEW[1] + slope*(x - NEW[0])
    p, q, c = 71, 79, 6
    print("Same (1/4, 23/8) at p=71 and q=79, lower ordinates 6 and 7")
    for depth, row in enumerate(reader["layers"](A, B)):
        a, u = observation(row, depth, p, c)
        b, v = observation(row, depth, q, c + 1)
        s, t = p - a - 1, b + 1
        k, d = t*p + s*q, s*t
        assert (s, t, k, d) == (52, 21, 5599, 1092) and 0 <= d <= k
        total = list(accumulate(accumulate(row)))[c]
        assert t*u + s*v == k*total + d*row[c+1]
        print(f"depth {depth}, {t}*{u} + {s}*({v}) = {k}*({total}) + {d}*({row[c+1]})")


if __name__ == "__main__":
    compare_triples()
    adjacent()
    print("Finite checks only. Independence and tail growth remain untested.")
