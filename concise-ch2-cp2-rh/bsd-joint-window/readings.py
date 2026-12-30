"""Finite diagnostics for the joint tests and the spacing calculation."""

from itertools import accumulate, groupby
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))


def total(values):
    return tuple(accumulate(accumulate(values)))


def observe(a, b):
    rows = previous["layers"](a, b)
    lower, upper = next(rows), next(rows)
    return tuple(zip(total(lower), total(map(abs, lower)), total(upper)))


def tests(data, n, m):
    signed, magnitude, upper = data[n]
    return (m * abs(signed) <= magnitude, m * abs(signed) <= n*n,
            m * abs(upper) <= n*n)


def longest(data, start, m):
    runs = groupby(range(start, len(data)), lambda n: all(tests(data, n, m)))
    best = max((list(indices) for hit, indices in runs if hit), key=len, default=[])
    return (best[0], best[-1]) if best else None


def spacing(data, n, s):
    q, r = divmod(n, s)
    return (s-r-1) * data[q-1][0] + (r+1) * data[q][0]


def band(a, n, y):
    """Check rounding, the shifted endpoints and one full square of gain."""
    x = n // (4*a)
    if not (a >= 1 and 4*a <= n and 0 <= y <= x):
        raise ValueError("Outside the spacing range")
    return (4*a*x <= n <= 8*a*x and 2*a*(y+x) <= n and
            n//(y+x)-1 >= a and 128*a*a*sum(range(y+1, y+x+1)) >= n*n)


if __name__ == "__main__":
    data = observe(-1, 1)
    print("A = -1, B = 1, depths 0 and 1")
    print("n, signed, magnitude, next signed, then relative, square and next square at m = 300")
    for n in (127, 233, 234, 243, 244, 1000):
        print(n, *data[n], *tests(data, n, 300))
    for m in (100, 300):
        print("Longest inclusive interval in [100, 1000] for m =", m, longest(data, 100, m))
    for n in range(1, len(data)):
        if sum(spacing(data, n, s) for s in range(1, n+1)) != data[n][2]:
            raise ValueError(f"Spacing mismatch at {n}")
    print("Checked the signed spacing identity at", len(data)-1, "endpoints")
