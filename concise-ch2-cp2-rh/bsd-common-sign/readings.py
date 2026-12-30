"""Finite BYnPeak checks on y² = x³ + 8. No asymptotic inference or input to Lean."""

from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path

LIMIT = 1000
CURVE = (0, 8)
D, S, T = 2, 3, 42
LENGTH = 3
M = 100
SCALE = 2*S*S*M


def divide(row):
    result = [0]*len(row)
    for d in range(1, len(row)):
        for k in range(d, len(row), d):
            result[k] += row[d]
    return result


def totals(row):
    return list(accumulate(accumulate(row)))


def products(primes):
    # Each power p^k contributes one appearance at every multiple of p^k.
    lengths = [0]*(LIMIT+1)
    for p in primes:
        power = p
        while power <= LIMIT:
            for u in range(power, LIMIT+1, power):
                lengths[u] += 1
            power *= p
    return {u: lengths[u] for u in range(2, LIMIT+1)
            if gcd(u, T) == 1 and (u**3 <= LIMIT or lengths[u] >= LENGTH)}


def inspect():
    reader = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
    primes = [p for p in reader["PRIMES"] if p <= LIMIT]
    f = reader["coefficients"](*CURVE)[:LIMIT+1]
    h = reader["omitted"](*CURVE)
    assert len(f) == LIMIT+1 and h and S == D+1
    # This checks the exclusion and gap only on the finite interval.
    assert all(h % p and S*(abs(f[p])+2) <= D*p for p in primes if T % p)
    lengths = products(primes)
    assert lengths[5] == 1 and lengths[125] == lengths[475] == 3 and 25 not in lengths
    # Delete multiples of u (including repeated factors) before any passes.
    complements = {u: [v if j % u else 0 for j, v in enumerate(f)] for u in lengths}
    row = f
    samples = {}
    checked = 0
    print("A B d s t a m scale", *CURVE, D, S, T, LENGTH, M, SCALE)
    print("depth n full cutoff allowance products worst_u complement signed_min peak_sign")
    for i in range(3):
        if i:
            row = divide(row)
            complements = {u: divide(values) for u, values in complements.items()}
        full = totals(row)
        rest = {u: totals(values) for u, values in complements.items()}
        for n in range(343, LIMIT+1):
            r = 1 + isqrt(n) + 4*sum(p <= n for p in primes)
            allowance = i*sum(abs(sum((n+1-p*j)*row[j] for j in range(1, n//p+1)))
                              for p in primes if r < p <= n)
            readings = {u: rest[u][n] for u, j in lengths.items()
                        if u <= n and (u**3 <= n or j >= LENGTH)}
            checked += len(readings)
            # Choose one orientation before comparing any complementary reading.
            # The minimum over all allowed corrections occurs at an interval end.
            sign = 1 if full[n] >= 0 else -1
            worst = min(readings, key=lambda u: sign*readings[u])
            margin = min(abs(full[n]), sign*readings[worst]) - allowance
            peak = sign if SCALE*margin > n*n else 0
            possible = [z for z in (-1, 1) if all(
                z*SCALE*(x-t) > n*n for x in [full[n], *readings.values()]
                for t in (-allowance, allowance))]
            assert possible == ([peak] if peak else [])
            if n in (700, 780, 800, LIMIT):
                print(i, n, full[n], r, allowance, len(readings), worst, readings[worst], margin, peak)
                if i == 1:
                    samples[n] = full[n], allowance, readings[475], margin, peak
    assert samples[700] == (14908, 2206, 5868, 3662, 1)
    # At 780 the raw complement has the right sign, but a correction can reverse it.
    assert samples[780] == (14465, 3438, 2225, -1213, 0)
    assert samples[800] == (12157, 3872, -883, -4755, 0)
    assert M*abs(samples[800][0]) > 800**2
    assert samples[1000][-2:] == (624, -1)
    print("Checked", checked, "eligible complements across", 3*(LIMIT-342), "depth/endpoint pairs.")
    return samples


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the finite comparisons are checked.")
    inspect()
