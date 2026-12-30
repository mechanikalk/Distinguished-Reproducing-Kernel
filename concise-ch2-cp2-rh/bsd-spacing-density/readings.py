"""Finite checks using only the original coefficient generator. No proof data."""
from collections import Counter
from fractions import Fraction
from itertools import accumulate
from math import gcd
from pathlib import Path
from runpy import run_path

general = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
LIMIT = general["LIMIT"]
PERIODS = (1, 2, 3, 5, 6, 9, 15, 21, 25, 35, 77, 105, 210, 385, 2310, 30030)


def double(row):
    return list(accumulate(accumulate(row)))


def restricted(row, t):
    # Filter spacings, leaving row[d] untouched even if d shares primes with t.
    out = [0] * (LIMIT + 1)
    for spacing in range(1, LIMIT + 1):
        if gcd(spacing, t) == 1:
            for d in range(1, LIMIT // spacing + 1):
                out[d * spacing] += row[d]
    return double(out)


def check():
    stats = Counter()
    periods = {}
    for t in PERIODS:
        m = sum(gcd(i, t) == 1 for i in range(1, t+1))
        # Use all divisors here, independently of the endpoint.
        assert m * sum(t//d for d in range(1, t+1) if t % d == 0) <= t*t
        periods[t] = m
    for curve, expected in general["SAMPLES"].items():
        layers = list(general["layers"](*curve))
        for i, row in enumerate(layers[:-1]):
            orig = double(layers[i+1])
            assert orig[-1] == expected[i+1]
            assert restricted(row, 1) == orig
            assert restricted(row, 3) == restricted(row, 9)
            # Earlier means strictly earlier, including when n itself divides t.
            for t, m in periods.items():
                hit = restricted(row, t)
                largest = Fraction(0)
                for n in range(1, LIMIT+1):
                    diff = orig[n] - hit[n]
                    assert m * abs(diff) * largest.denominator <= (t-m) * n*n * largest.numerator
                    if diff:
                        stats["positive" if diff > 0 else "negative"] += 1
                    stats["bounds"] += 1
                    if 2*t <= 3*m and 1 < t <= n:
                        stats["dense"] += 1
                        assert 2 * abs(diff) * largest.denominator <= n*n * largest.numerator
                    largest = max(largest, Fraction(abs(orig[n]), n*n))
                if t == 3:
                    # Three is omitted on the initial row. Moving this restriction
                    # from the spacing to the input agrees at i=1 on the samples.
                    other = restricted([x if d % t else 0 for d, x in enumerate(row)], 1)
                    assert (other == hit) == (i == 1)
                    stats["equal" if other == hit else "different"] += 1
                stats["periods"] += 1
    return dict(stats)


if __name__ == "__main__":
    print(check())
