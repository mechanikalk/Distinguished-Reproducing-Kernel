"""Finite comparison on the selected cube, independent of Lean."""
from fractions import Fraction as F
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path

parent = run_path(str(Path(__file__).resolve().parents[1] / "readings.py"))
rows = parent["rows"]
general = parent["general"]
points = ((F(-2), F(0)), (F(-7, 4), F(13, 8)), (F(-7, 4), F(-13, 8)))


def reduce(q, p):
    return q.numerator * pow(q.denominator, -1, p) % p


def mark(p):
    assert general["omitted"](0, 8) % p
    hits = [1+x+p*y for y in range(p) for x in range(p)
            if general["error"](0, 8, x, y) % p == 0]
    result = []
    for x, y in points:
        assert general["error"](0, 8, x, y) == 0
        index = 1+reduce(x, p)+p*reduce(y, p)
        assert index in hits
        rest = [t for t in hits if t != index]
        result.append((index, len(rest), sum(rest)))
    assert len({c for _, c, _ in result}) == 1
    assert all(result[0][2] != s for _, _, s in result[1:])
    r = p+1
    L = lcm(*range(1, r+1))
    for i, g in enumerate(rows["layers"](0, 8)[:3]):
        E = parent["square"](g, r, L)[-1]
        for _, c, _ in result:
            assert ((r**3*(L//p)*c-E) % p == 0) == (i == 1)
    return result


def examples():
    return [(p, mark(p)) for p in rows["PRIMES"]
            if p+1 <= isqrt(rows["LIMIT"]) and general["omitted"](0, 8) % p]


if __name__ == "__main__":
    print("Each triple gives index removed, remaining affine count and remaining index sum.")
    print("p   (-2,0)    (-7/4,13/8)    (-7/4,-13/8)")
    for prime, results in examples():
        print(prime, *results)
