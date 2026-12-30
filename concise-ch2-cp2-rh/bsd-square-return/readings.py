"""Integer checks on the existing grids and divisor scans. No data are sent to Lean."""

from itertools import combinations, product
from math import isqrt
from pathlib import Path
from runpy import run_path

prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-gate-balance/readings.py"))
cells, reader = prior["cells"], prior["reader"]
divisor, totals = prior["divisor"], prior["totals"]


def allowed(y, t, v):
    """All nonnegative u such that 8 |u Y + v U| ≤ U."""
    if t == 0:
        assert y == 0
        return 0, None
    if y >= 0:
        return 1, 0
    step = -8*y
    return ((8*v-1)*t + step-1)//step, (8*v+1)*t//step


def positions(p, y, n, q, v, hits):
    # All common denominators in the radius-one box are one.
    pairs = list(product((-1, 0, 1), repeat=2))
    index = {(x, z): 1 + x % p + p*(z % p) for x, z in pairs}
    assert len(set(index.values())) == len(pairs)
    points = {pair for pair in pairs if reader["error"](-1, 1, *pair) == 0}
    assert {pair for pair in pairs if index[pair] in hits} == points
    t = n*(n+1)//2
    assert len(points) == 6
    N = len(hits) + 1
    true_pass = 8*abs(N*q*y + v*t) <= t
    values = {}
    accepted_misses = set()
    for k in range(len(pairs)+1):
        for marks in combinations(pairs, k):
            rest = hits.difference(index[pt] for pt in marks)
            b = 1 + len(rest) + k
            passes = 8*abs(b*q*y + v*t) <= t
            misses = len(set(marks) - points)
            assert b == N + misses
            if true_pass:
                assert passes == (misses == 0)
            if passes:
                accepted_misses.add(misses)
                values[frozenset(marks)] = len(rest), sum(rest)
    for old, (count, value) in values.items():
        sums = set()
        for pt in points - old:
            after, total = values[old | {pt}]
            assert after+1 == count and total+index[pt] == value
            assert total not in sums
            sums.add(total)
    assert len(accepted_misses) <= 1
    if true_pass:
        assert len(values) == 64 and accepted_misses == {0}
    if p == 5 and q == 1 and n == 121:
        assert accepted_misses == {1} and len(values) == 192
        assert frozenset({(0, 0)}) in values and frozenset() not in values
        print(f"At p=5, j=1, n={n}, Y={y}, U={t}, N={N}, exactly the 192 lists with one miss pass.")
    return bool(values) and not true_pass


def check():
    rows = list(reader["layers"](-1, 1))
    limit = len(rows[0])-1
    squares = triples = successes = wrong = false_lists = 0
    for p in (5, 7, 11, 13, 17, 19, 29, 31, 53, 97, 101, 997):
        if not reader["omitted"](-1, 1) % p:
            continue
        hits = cells["grid"](-1, 1, p)
        N = len(hits)+1
        for j, (row, after) in enumerate(zip(rows, rows[1:]), 1):
            q, v = (p-1)**(j-1), p**j
            assert N*q <= 3*v and row[p]+N == p+j
            keep = list(row)
            power = 1
            while power <= limit:
                keep[power] = 0
                power *= p
            outer = divisor(keep)
            Y = totals(outer)
            assert all(a+b == c for a, b, c in zip(outer, divisor(
                [z-x for z, x in zip(row, keep)]), after))
            power = 2
            while power <= limit:
                assert outer[power] == Y[power] - 2*Y[power-1] + Y[power-2] >= 0
                common = [allowed(Y[n], n*(n+1)//2, v) for n in range(power-2, power+1)]
                if max(lo for lo, _ in common) <= min(hi for _, hi in common if hi is not None):
                    assert 2*v <= power**2
                triples += 1
                power *= 2
            for r in range(1, isqrt(limit)+1):
                n = r*r
                t = n*(n+1)//2
                lo, hi = allowed(Y[n], t, v)
                squares += 1
                if lo <= N*q <= hi:
                    assert lo == hi == N*q
                    if successes == 0:
                        print(f"First passing example p={p}, j={j}, n={n}, Y={Y[n]}, U={t}, N={N}.")
                    successes += 1
                elif lo <= hi:
                    wrong += 1
                false_lists += positions(p, Y[n], n, q, v, hits)
    assert successes and wrong
    print(f"{squares} square checks on y^2=x^3-x+1. The actual multiplier passed "
          f"{successes} times. Only other multipliers passed {wrong} times.")
    print(f"{false_lists} squares admitted lists with false marks and rejected all genuine lists.")
    print(f"{squares*512} list tests, including each fresh true insertion into a passing list.")
    print(f"{triples} consecutive endpoint triples ending at powers of two, all count multipliers checked.")
    print("Finite checks only. No inference of fading or independence.")


if __name__ == "__main__":
    check()
