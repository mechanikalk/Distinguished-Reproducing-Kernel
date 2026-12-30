"""Exact finite examples of the square decompositions. No growth inference."""
from math import isqrt
from pathlib import Path
from runpy import run_path

rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
LIMIT, PRIMES = rows["LIMIT"], rows["PRIMES"]


def spacing(g, n, d):
    return sum((n + 1 - d*m)*g[m] for m in range(1, n//d + 1))


def check(curve, i, r, n, extra=()):
    """Evaluate both totals directly and also split them at the specified support."""
    assert 0 <= n <= r*r <= LIMIT
    layers = rows["layers"](*curve)
    f, g, h = layers[0], layers[i], layers[i+1]
    fresh = {p for p in PRIMES if r < p <= n and p not in extra}
    seen = set()
    for p in fresh:
        assert g[p] == f[p] + i
        for k in range(p, n+1, p):
            assert k not in seen and k//p <= r and k % (p*p)
            seen.add(k)
            assert g[k] == g[p]*g[k//p]
    a = {p: spacing(g, n, p) for p in fresh}
    total = rows["totals"](g[:n+1])[-1]
    inside = sum((n+1-k)*g[k] for k in range(1, n+1) if k not in seen)
    outer = sum(g[p]*a[p] for p in fresh)
    base = sum(f[p]*a[p] for p in fresh)
    unit = sum(a.values())
    assert total == inside + outer
    assert outer == base + i*unit
    left = sum((p-g[p])*a[p] for p in fresh)
    index = sum(p*a[p] for p in fresh)
    assert outer + left == index
    rest = sum(spacing(g, n, d) for d in range(1, n+1) if d not in fresh)
    successor = rows["totals"](h[:n+1])[-1]
    assert successor == unit + rest
    budget = sum((n+1-k) for k in seen)
    assert budget == sum(spacing([1]*(r+1), n, p) for p in fresh) <= n*n
    return total, inside, outer, base, unit, left, index, successor, rest


def check_blank_mark(r):
    """BVOrigin's dependent mark on y² = x³ − x. Count the cells directly."""
    assert 3 <= r and r*r <= LIMIT
    n = r*r
    g = rows["layers"](-1, 0)[1]
    signed = 0
    for p in PRIMES:
        if r < p <= n:
            hits = {(x, y) for x in range(p) for y in range(p)
                    if (x**3 - x - y*y) % p == 0}
            hits.remove((0, 0))
            assert len(hits) == p - g[p]
            signed += len(hits)*spacing(g, n, p)
    assert signed == check((-1, 0), 1, r, n)[5]
    return signed


if __name__ == "__main__":
    tests = 0
    for curve in rows["CURVES"]:
        for i in rows["DEPTHS"]:
            for r in range(1, isqrt(LIMIT)+1):
                for n in sorted({0, r, r*r//2, r*r-1, r*r}):
                    for extra in ((), PRIMES[::3]):
                        check(curve, i, r, n, extra)
                        tests += 1
    print(tests, "finite decompositions checked")
    print("Example for (-1, 1) at depth 1")
    print("r  T   inside  outer  base  unit  left  index   next   rest")
    for r in (3, 5, 8, 10, 15, 20, 30):
        print(r, *check((-1, 1), 1, r, r*r))
    print("Contribution after deleting (0,0) on y² = x³ − x")
    for r in (3, 5, 8, 10):
        print(r, check_blank_mark(r))
