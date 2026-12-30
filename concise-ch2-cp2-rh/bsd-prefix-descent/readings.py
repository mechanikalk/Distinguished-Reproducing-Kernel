"""Finite checks on the same equations and divisor pass. No data go to Lean."""

from fractions import Fraction
from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

root = Path(__file__).resolve().parents[1]
reader = run_path(str(root / "bsd-general/readings.py"))
scan = run_path(str(root / "bsd-grid-rate/readings.py"))
divisor, totals = scan["divisor"], scan["totals"]


def gaps(n):
    def spacing(d):
        q = n // d
        return d * (q * (n + 1) - d * q * (q + 1) // 2)

    return [spacing(d) - spacing(d + 1) for d in range(1, n + 1)]


def check(row, weights, examples):
    size = len(row) - 1
    l = lcm(*range(1, size + 1))
    prefix = [0, *accumulate((l // d) * row[d] for d in range(1, size + 1))]
    signed = list(accumulate(prefix))
    absolute = list(accumulate(map(abs, prefix)))
    before, after = totals(row), totals(divisor(row))
    opposite = 0
    for n, gap in enumerate(weights):
        pos = neg = 0
        for d, r in enumerate(gap, 1):
            value = r * prefix[d]
            if value < 0:
                neg -= value
            else:
                pos += value
        g = pos + neg
        assert pos - neg == l * after[n]
        assert g - l * abs(after[n]) == 2 * min(pos, neg)
        assert abs(signed[n]) <= absolute[n]
        assert l * abs(after[n]) <= g <= n * absolute[n]
        assert n * (absolute[n] - absolute[n - n // 4]) <= 2 * g
        if pos and neg:
            opposite += 1
        if n in examples:
            assert pos == neg > 0 and before[n]
            print(f"n={n}, T(F)={before[n]}, T(DF)={after[n]}, "
                  f"positive and negative magnitudes both {Fraction(pos, l)}")
    return opposite


def main():
    limit = 256
    weights = [gaps(n) for n in range(limit + 1)]
    for n, row in enumerate(weights):
        assert sum(row) == n * (n + 1) // 2
        assert all(0 <= r <= n and 2 * d <= n + r for d, r in enumerate(row, 1))
        if n >= 4:
            assert n <= 8 * (n // 4)
            assert all(n <= 2 * r for r in row[n - n // 4:])
    count = mixed = 0
    branches = set()
    for a, b in ((0, 8), (-1, 1), (-1, 0), (0, 1)):
        rows = [row[:limit + 1] for row in reader["layers"](a, b)]
        for i, (row, after) in enumerate(zip(rows, rows[1:])):
            assert tuple(divisor(row)) == tuple(after)
            mixed += check(row, weights, (50, 145) if (a, b, i) == (0, 8, 0) else ())
            count += 1
            for p in (5, 7, 11, 13):
                if reader["omitted"](a, b) % p == 0:
                    continue
                power = p if row[p] else p * p
                assert row[power]
                branches.add(power == p)
                left = [v if gcd(n, power) == 1 else 0 for n, v in enumerate(row)]
                right = [v if n % power == 0 and gcd(n // power, power) == 1 else 0
                         for n, v in enumerate(row)]
                assert left[1] == 1 and right[power] == row[power]
                assert all(x * y == 0 for x, y in zip(left, right))
                for part in (left, right):
                    mixed += check(part, weights, ())
                    count += 1
    assert len(branches) == 2
    print(f"Checked {count} rows, each at endpoints 0 through {limit}. "
          f"Both first-power branches occurred. {mixed} comparisons had both signs.")


if __name__ == "__main__":
    main()
