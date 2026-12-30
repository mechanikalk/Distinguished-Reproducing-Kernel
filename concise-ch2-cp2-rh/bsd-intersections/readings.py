"""Finite signed scans at consecutive divisor depths on the same curve."""

from functools import lru_cache
from itertools import accumulate
from math import comb
from pathlib import Path
from runpy import run_path


general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
LIMIT = general["LIMIT"]
PRIMES = general["PRIMES"]
CURVES = ((0, 8), (-7, 10), (-1, 0), (-1, 1))
DEPTHS = range(3)
ORDERS = range(1, 7)


def totals(row):
    return tuple(accumulate(accumulate(row)))


def full(row):
    """Send every entry to all its positive multiples."""
    result = [0]*len(row)
    for d in range(1, len(row)):
        for n in range(d, len(row), d):
            result[n] += row[d]
    return tuple(result)


# A separate computation stops each input scan before the current index.
PROPER = tuple(tuple(d for d in range(1, n//2+1) if n % d == 0)
               for n in range(LIMIT+1))


def proper(row):
    return tuple(sum(row[d] for d in ds) for ds in PROPER)


@lru_cache(None)
def layers(A, B):
    rows = [general["coefficients"](A, B)]
    for _ in range(max(DEPTHS)+max(ORDERS)):
        rows.append(full(rows[-1]))
    return tuple(rows)


def difference(rows, depth, j):
    """Compute the signed j-th forward difference without proper scans."""
    weights = [(-1)**(j-k)*comb(j, k) for k in range(j+1)]
    return tuple(sum(w*v for w, v in zip(weights, values))
                 for values in zip(*rows[depth:depth+j+1]))


def passes(row):
    """Yield a proper pass and the full pass from the same preceding row."""
    for j in ORDERS:
        new = proper(row)
        yield j, new, full(row)
        row = new


def faces(g, h, p):
    """Read both p-free double totals and the exact-one-p double total.

    The latter is accumulated directly at the original scale up to
    N = p(m+1)−1. No coefficient or edge formula enters these sums.
    """
    stop = len(g)//p
    left = totals(g[d] if d % p else 0 for d in range(stop))
    right = totals(h[d] if d % p else 0 for d in range(stop))
    last = totals(g[d] if d % p == 0 and d % (p*p) else 0 for d in range(len(g)))
    for m in range(stop):
        N = p*(m+1)-1
        yield m, N, left[m], right[m], last[N]


if __name__ == "__main__":
    print("A B depth    signed double totals at", LIMIT, "for orders", *ORDERS)
    for A, B in CURVES:
        for depth in DEPTHS:
            print(A, B, depth, *(totals(g)[LIMIT] for _, g, _ in passes(layers(A, B)[depth])))
