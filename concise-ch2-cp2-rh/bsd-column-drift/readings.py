"""Finite comparisons using the original coefficient and divisor scans."""
from functools import lru_cache
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).resolve().parents[1] / "bsd-sign-return/readings.py"))
base, reader = previous["base"], previous["reader"]
primes, limit = base["PRIMES"], base["LIMIT"]
curves = [previous["CURVE"], *base["SAMPLES"], (0, 8), (-7, 10)]


def weight(n, d):
    q = n // d
    return q * (n + 1) - d * q * (q + 1) // 2


@lru_cache(None)
def totals(row):
    return reader["totals"](reader["full"](row))


def compare(a, b, i, n, extra=1):
    if not (0 <= i < 8 and 0 <= n <= limit and extra > 0):
        raise ValueError("Invalid depth, endpoint or exclusion")
    before, after = reader["layers"](a, b)[i:i+2]
    t = abs(base["omitted"](a, b)) * extra
    if t == 0:
        raise ValueError("Singular equation")
    # Finite checks use the same g and exclusion at every endpoint.
    # Only bcd_rule establishes a uniform multiplier for all powers.
    g = 1
    rows = {}
    for p in primes:
        if t % p == 0:
            continue
        count = base["count"](a, b, p)
        assert count + before[p] == p + 1 + i
        column = []
        d, omitted = p, 2
        while d <= limit:
            if before[d] >= d:
                t *= p
                break
            column.append((d, omitted))
            d *= p
            omitted *= 2
        else:
            for d, omitted in column:
                gap = d - before[d]
                g = max(g, (count * (d // p) + gap - 1) // gap)
                rows[d] = p, count, omitted
    l = lcm(*(count for _, count, _ in rows.values()))
    k = l*g
    units = increase = repeated = powers = 0
    for d, (p, count, omitted) in rows.items():
        if d > n:
            continue
        powers += 1
        prev = d // p
        u = k * (d - before[d]) // count - l * prev
        assert u >= 0 and count*(u+l*prev) == k*(d-before[d])
        increase += weight(n, d)*(after[d]-before[d])
        if prev == 1:
            units += weight(n, d)
            assert after[d] == before[d]+1
            assert count*(u+l) + k*(i+1) == count*k
        else:
            repeated += 1
            old = k * (prev-before[prev]) // count - l*(prev // p)
            r = after[omitted]
            assert count*u + k*r == count*(k*after[prev] + p*old)
            assert r >= 0 and after[d]-before[d] == after[prev]
            assert p * weight(n, d) <= weight(n, prev)
    assert g*increase >= units

    # Recompute the three totals independently using all divisors.
    def split(layer):
        rough = tuple(x if gcd(t, d) == 1 else 0 for d, x in enumerate(layer))
        part = tuple(x if d in rows else 0 for d, x in enumerate(rough))
        rest = tuple(x-y for x, y in zip(rough, part))
        whole, piece, other = (totals(row)[n] for row in (rough, part, rest))
        assert piece+other == whole
        return whole, piece, other, rest
    x, first, r, old = split(before)
    y, last, s, new = split(after)
    assert increase == last-first and y-x == increase+s-r
    for d in range(1, n+1):
        if old[d] != new[d]:
            assert gcd(t, d) == 1 and d not in rows and d != 1
            assert len([p for p in primes if d % p == 0]) >= 2
    return powers, repeated, g, units, increase, s-r, y-x


def sample():
    cases = powers = higher = 0
    for a, b in curves:
        for i in range(5):
            for n in (0, 1, 3, 17, 100, 307, 1000):
                for extra in (1, 5*7*11):
                    count, repeated, *_ = compare(a, b, i, n, extra)
                    cases += 1
                    powers += count
                    higher += repeated
    return cases, powers, higher


if __name__ == "__main__":
    print("Cases, powers and repeated powers checked", *sample())
    print("Equation", curves[0], "through", limit)
    print("Depth, powers, repeated powers, g, units, signed increase, remainder change, full change")
    for depth in range(5):
        print(depth, *compare(*curves[0], depth, limit))
