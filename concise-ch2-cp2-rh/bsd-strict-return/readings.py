"""Finite arithmetic checks of the split. No values are read by Lean."""
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from runpy import run_path

reader = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
CURVE = (0, 8)
MASK = reader["omitted"](*CURVE)
PRIMES = reader["PRIMES"]
LIMIT = reader["LIMIT"]
POINT = Fraction(-7, 4), Fraction(13, 8)


def double(x, y):
    slope = 3*x*x / (2*y)
    z = slope*slope - 2*x
    return z, slope*(x-z) - y


def residue(a, p):
    return a.numerator * pow(a.denominator, -1, p) % p


@lru_cache(None)
def cell(point, p):
    x, y = point
    if (MASK * x.denominator * y.denominator) % p == 0:
        return 0
    a, b = residue(x, p), residue(y, p)
    assert reader["error"](*CURVE, a, b) % p == 0
    return 1+a+p*b


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1, n+1) if n % d == 0)


@lru_cache(None)
def marks(point, n):
    return tuple((p, cell(point, p)) for p in PRIMES if n % p == 0)


def split(g, trial, point, n):
    rest = sum((1-sum(t for _, t in marks(point, d))) * g[n//d] for d in divisors(n))
    marked = sum(t * trial[n//p] for p, t in marks(point, n))
    return rest, marked, rest+marked


def inspect():
    rows = tuple(reader["layers"](*CURVE))
    for point, indices in [(POINT, (1, 2, 4, 8)), (double(*POINT), (2, 13, 26, 52))]:
        assert reader["error"](*CURVE, *point) == 0
        print("Point", *point)
        for i, (g, h) in enumerate(zip(rows, rows[1:])):
            assert h[2] == i+1
            for n in range(1, LIMIT+1):
                assert split(g, h, point, n)[2] == h[n]
            for d in indices:
                assert all(not t for _, t in marks(point, d))
                for p in PRIMES:
                    n = d*p
                    if n > LIMIT:
                        break
                    for trial in rows:
                        w = split(g, trial, point, n)[2]
                        assert w-h[n] == cell(point, p)*(trial[d]-h[d])
        for p in PRIMES:
            t = cell(point, p)
            if t and p > 2*abs(point[1].numerator):
                assert p*p <= 2*point[1].denominator*t
        print("d =", *indices, "checked through", LIMIT)
    print("First successor at n = 2p, p = 11")
    print("depth  value_at_2  complement  marked  output  difference")
    for depth, trial in enumerate(rows):
        a, b, z = split(rows[0], trial, POINT, 22)
        print(depth, trial[2], a, b, z, z-rows[1][22])


if __name__ == "__main__":
    inspect()
