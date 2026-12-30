"""Finite illustrations of the existing grid and signed totals. Lean uses no samples."""
from functools import lru_cache
from itertools import accumulate
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
A, B = -7, 10
LEFT = ((1, 2), (-1, 4))
RIGHT = ((2, 2), (-2, 4))
MARK = (1, 2)
MISS = (1, 0)


@lru_cache(None)
def grid(p):
    return frozenset((x, y) for x in range(p) for y in range(p)
                     if base["error"](A, B, x, y) % p == 0)


def scan(p, marks):
    cells = grid(p) - {(x % p, y % p) for x, y in marks}
    return len(cells), sum(1 + x + p*y for x, y in cells)


@lru_cache(None)
def layers():
    return tuple(base["layers"](A, B))


def double(row):
    return tuple(accumulate(accumulate(row)))


@lru_cache(None)
def stride(i, p):
    row = layers()[i]
    return double(row[n//p] if n % p == 0 else 0 for n in range(len(row)))


def read(i, p, marks):
    """Compute the corrected row first, then do the two running sums."""
    count, _ = scan(p, marks)
    displacement = p - count - i
    g = layers()[i]
    return double(value - (displacement*g[n//p] if n % p == 0 else 0)
                  + (p*g[n//(p*p)] if n % (p*p) == 0 else 0)
                  for n, value in enumerate(g))


def sample(p, i, n):
    original = read(i, p, ())
    a, b = read(i, p, LEFT), read(i, p, RIGHT)
    repeated, changed = read(i, p, LEFT+(MARK,)), read(i, p, RIGHT+(MARK,))
    return p, i, n, *scan(p, LEFT), a[n], b[n], repeated[n], changed[n], stride(i, p)[n], original[n]-a[n]


if __name__ == "__main__":
    print("Finite checks on y² = x³ − 7x + 10. Each comparison uses one p, i and n.")
    print("I =", LEFT, "J =", RIGHT, "insert", MARK)
    print("p i n count index_sum U_I U_J U_I+ U_J+ stride U_empty−U_I")
    for prime in (5, 7, 11):
        for depth in range(5):
            print(*sample(prime, depth, base["LIMIT"]))
