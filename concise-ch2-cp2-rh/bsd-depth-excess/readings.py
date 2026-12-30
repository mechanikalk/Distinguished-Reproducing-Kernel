"""Finite checks on the existing short cubic rows. No proof data go to Lean."""

from collections import Counter
from itertools import accumulate, combinations
from math import gcd, isqrt, lcm, prod
from pathlib import Path
from runpy import run_path

general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
LIMIT = general["LIMIT"]
PRIMES = general["PRIMES"]
CLEAR = lcm(*range(1, LIMIT + 1))


def scan(row, mask):
    """Read the nonnegative row at the same clearing for every endpoint."""
    terms = (CLEAR // d * abs(row[d]) if gcd(d, mask) == 1 else 0
             for d in range(1, LIMIT + 1))
    return list(accumulate(terms, initial=0))


def totals(row):
    return list(accumulate(accumulate(row)))


def check_signs(rows, i, G, h, counts):
    # The test uses actual coefficient values, without presuming a pick exists.
    for p in PRIMES:
        q = p * p
        if h % p == 0 or p <= i*i or q > LIMIT:
            continue
        if G[p] > 0 and p <= i*i + G[p]**2:
            counts["large_gap"] += 1
            continue
        d = p if G[p] < 0 else q
        assert G[d] < 0
        counts["negative_prime" if d == p else "negative_square"] += 1
        for F in rows[:i]:
            assert any(F[m] < 0 for m in (p, d))
            counts["earlier_divisors"] += 1

    absolute = totals(map(abs, G))
    signed = totals(G)
    for d in range(1, LIMIT + 1):
        if G[d] >= 0:
            continue
        # On the surviving part, moving to d*n forces a loss at
        # least as large as the unsigned total through n.
        rough = totals(abs(G[m]) if gcd(m, d) == 1 else 0 for m in range(LIMIT//d + 1))
        for n in range(1, LIMIT//d + 1):
            assert rough[n] <= absolute[d*n] - abs(signed[d*n])
            counts["loss"] += 1


def check():
    counts = Counter()
    for a, b in general["SAMPLES"]:
        h = general["omitted"](a, b)
        rows = tuple(general["layers"](a, b))
        for (i, G), (j, H) in combinations(enumerate(rows), 2):
            for p in PRIMES:
                assert H[p] - G[p] == j - i, (a, b, i, j, p)
                assert G[p] or H[p], (a, b, i, j, p)
                counts["pairs"] += 1
                counts["zero_earlier"] += G[p] == 0
                counts["zero_later"] += H[p] == 0

        for i, G in enumerate(rows):
            check_signs(rows, i, G, h, counts)
            V = scan(G, h)
            cutoff = 2 * (i*i + i + 4)
            s = h * prod(p for p in PRIMES if p < cutoff)
            U = scan([1] * (LIMIT + 1), s)
            W = scan(G, s)
            for p in PRIMES:
                q = p*p
                if q > LIMIT or h % p == 0:
                    continue
                # Split the removed column by q divisibility. The three
                # contributions come from d, pd and qd with p absent from d.
                j = p * abs(G[p]) + abs(G[q])
                k = q + j
                after = scan(G, p*h)
                prime = square = 0
                for y in range(1, LIMIT // q + 1):
                    if gcd(y, p*h) == 1:
                        prime += CLEAR // (p*y) * abs(G[p*y])
                        square += CLEAR // (q*y) * abs(G[q*y])
                    assert q * prime == p * abs(G[p]) * after[y], (a, b, i, p, y)
                    assert q * square == abs(G[q]) * after[y], (a, b, i, p, y)
                    assert k * after[y] <= q * V[q*y], (a, b, i, p, y)
                    counts["slices"] += 1

                if p < cutoff:
                    continue
                r = p - 1
                gain = p * (p*q)**2 <= r * (r*k)**2
                if not G[p]:
                    # The column inequality can fail without the live prime.
                    counts["zero_excluded"] += 1
                    counts["zero_failed_gain"] += not gain
                    continue
                assert j >= 2*p - (i*i + i + 1), (a, b, i, p)
                assert gain, (a, b, i, p)
                counts["unit_gain" if abs(G[p]) == 1 else "larger_gain"] += 1
                # At period p there are exactly p-1 surviving positions.
                for x in range(1, isqrt(LIMIT) // p + 1):
                    assert p * U[x]**2 <= r * (2*W[(p*x)**2])**2, (a, b, i, p, x)
                    counts["weighted"] += 1
    return counts


def example():
    """Show how much of the unsigned total remains at one finite endpoint."""
    for i, row in enumerate(general["layers"](-1, 1)):
        a, t = totals(map(abs, row))[-1], totals(row)[-1]
        assert t == general["SAMPLES"][-1, 1][i]
        yield i, a, t, a - abs(t)


if __name__ == "__main__":
    counts = check()
    print(f"Checked {len(general['SAMPLES'])} equations through {LIMIT}.")
    for name, value in sorted(counts.items()):
        print(name, value)
    print("A = -1, B = 1, endpoint", LIMIT)
    print("depth unsigned signed loss")
    for row in example():
        print(*row)
