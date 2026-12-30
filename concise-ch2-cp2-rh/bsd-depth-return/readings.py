"""Finite tests of the original totals. No sample establishes fading."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path

drift = run_path(str(Path(__file__).resolve().parents[1] / "bsd-column-drift/readings.py"))
reader = drift["reader"]
curves, primes, limit = drift["curves"], drift["primes"], drift["limit"]
depths = range(9)


@lru_cache(None)
def totals(a, b, i):
    return reader["totals"](reader["layers"](a, b)[i])


def first_reversal(a, b, i, j):
    """First endpoint with T_j < T_i, or None within the finite table."""
    if not 0 <= i < j < len(depths):
        raise ValueError("Expected 0 <= i < j <= 8")
    x, y = totals(a, b, i), totals(a, b, j)
    assert y[2] - x[2] == j-i
    return next((n for n in range(limit+1) if y[n] < x[n]), None)


@lru_cache(None)
def selected(t):
    return frozenset(p for p in primes if t % p)


@lru_cache(None)
def prime_unit(t):
    # For t = 0 every prime divides t, so this entire row vanishes.
    keep = selected(t)
    return drift["totals"](tuple(int(d in keep) for d in range(limit+1)))


@lru_cache(None)
def rest(a, b, i, t):
    # BPgRest is applied to the input of the last pass. Keep all
    # composites, including powers of primes outside the exclusion.
    keep = selected(t)
    source = reader["layers"](a, b)[i-1]
    return drift["totals"](tuple(0 if d in keep else x for d, x in enumerate(source)))


def split(a, b, i, j, n, t):
    """Return T_i, T_j, the two complementary totals and the prime unit."""
    if not (1 <= i < j < len(depths) and 0 <= n <= limit and t >= 0):
        raise ValueError("Expected positive depths i < j <= 8, endpoint in range and t >= 0")
    x, y = totals(a, b, i)[n], totals(a, b, j)[n]
    u, v, unit = rest(a, b, i, t)[n], rest(a, b, j, t)[n], prime_unit(t)[n]
    assert y-x == v-u + (j-i)*unit
    assert (y < x) == (u-v > (j-i)*unit)
    return x, y, u, v, unit


def sample():
    pairs = checks = 0
    reversals = {}
    for a, b in curves:
        mask = reader["general"]["omitted"](a, b)
        for i, j in combinations(depths, 2):
            pairs += 1
            first = first_reversal(a, b, i, j)
            if first is not None:
                reversals[a, b, i, j] = first
            if i == 0:
                continue  # The original row has no preceding divisor pass.
            for t in (0, 1, 2*3*5*7, mask):
                for n in range(limit+1):
                    split(a, b, i, j, n, t)
                    checks += 1
    return pairs, checks, reversals


if __name__ == "__main__":
    pairs, checks, reversals = sample()
    print("Depth pairs, prime splits, pairs with a reversal through", limit)
    print(pairs, checks, len(reversals))
    print("A B i j first reversal T_i T_j")
    for (a, b, i, j), n in reversals.items():
        print(a, b, i, j, n, totals(a, b, i)[n], totals(a, b, j)[n])
    a, b, i, j = -4, 1, 1, 2
    n = reversals[a, b, i, j]
    assert n == 449 and (totals(a, b, i)[n], totals(a, b, j)[n]) == (331, 275)
    print("At (-4, 1), depths 1 and 2, endpoint 449")
    print("t, first rest, second rest, prime unit, signed difference")
    for t in (0, 1, 210, reader["general"]["omitted"](a, b), n):
        x, y, u, v, unit = split(a, b, i, j, n, t)
        print(t, u, v, unit, v-u + (j-i)*unit)
    print("No finite sample proves fading.")
