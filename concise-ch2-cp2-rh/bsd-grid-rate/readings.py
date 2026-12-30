"""Independent finite checks of the row operations. These are not inputs to Lean."""
from fractions import Fraction
from itertools import accumulate, product
from math import prod
from pathlib import Path
from runpy import run_path

prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-uniform-loss/readings.py"))
reader = prior["reader"]
count, mask = reader["count"], reader["omitted"]
factors, column = prior["factors"], prior["column"]


def rate(a, b, i, primes):
    return prod(Fraction(p, p-1)**i * (Fraction(p, count(a, b, p)) if mask(a, b) % p else 1)
                for p in set(primes))


def totals(row):
    return list(accumulate(accumulate(row)))


def divisor(row):
    result = [0]*len(row)
    for d, value in enumerate(row[1:], 1):
        for n in range(d, len(row), d):
            result[n] += value
    return result


def check():
    cases = endpoints = 0
    for a, b in reader["SAMPLES"]:
        rows = list(reader["layers"](a, b))
        for i, (current, following) in enumerate(zip(rows, rows[1:])):
            full = totals(following)
            for primes in ((), (2,), (5,), (5, 5), (7, 5), (2, 3, 5, 7, 11)):
                allowed = set(primes)
                value = rate(a, b, i, primes)
                assert value > 0
                assert rate(a, b, i+1, primes) == value * prod(Fraction(p, p-1) for p in allowed)
                inside = [0] + [v if all(p in allowed for p, _ in factors(n)) else 0
                                for n, v in enumerate(current[1:], 1)]
                outside = [x-y for x, y in zip(current, inside)]
                left, right = divisor(inside), divisor(outside)
                assert all(x+y == z for x, y, z in zip(left, right, following))
                u, v = value.denominator, value.numerator
                residual = totals([0]+[u*t-v for t in left[1:]])
                other = totals([0]+[u*t+v for t in right[1:]])
                for n, x in enumerate(totals(left)):
                    assert residual[n] + v*n*(n+1)//2 == u*x
                    assert residual[n] + other[n] == u*full[n]
                    endpoints += 1
                cases += 1
            for p in (2, 3, 5, 7, 11):
                z = Fraction(1, p)
                trace = 1+p-count(a, b, p) if mask(a, b) % p else 0
                square = p if mask(a, b) % p else 0
                for k in (4, 8, 16):
                    coeff = [column(a, b, i, p, d) for d in range(k+1)]
                    # Multiply the finite column by the exact recurrence factors.
                    for _ in range(i):
                        coeff = [u-v for u, v in zip(coeff+[0], [0]+coeff)]
                    extended = [c - trace*d + square*e for c, d, e in
                                zip(coeff+[0, 0], [0]+coeff+[0], [0, 0]+coeff)]
                    assert extended[:k+1] == [1]+[0]*k
                    corrected = sum(x*z**j for j, x in enumerate(extended))
                    finite = sum(column(a, b, i, p, j)*z**j for j in range(k+1))
                    assert finite == corrected*rate(a, b, i, (p,))
    print(f"Verified {cases} splits and {endpoints} paired endpoints, including zero.")


def example():
    # Grid arithmetic only. No claim that a list satisfies the span exclusions.
    a, b, p = -1, 1, 5
    grid = {(x, y) for x, y in product(range(p), repeat=2) if reader["error"](a, b, x, y) % p == 0}
    assert count(a, b, p) == len(grid)+1 == 8 and mask(a, b) % p
    for marks in ({(0, 1)}, {(0, 0)}, {(0, 1), (1, 1)}, {(0, 1), (1, 0)}):
        j = len(marks)
        actual = rate(a, b, j-1, (p,))
        d = len(grid-marks)+j+1
        predicted = Fraction(p**j, d*(p-1)**(j-1))
        assert d == count(a, b, p) + len(marks-grid)
        assert (predicted == actual) == (marks <= grid)
        print(f"marks {sorted(marks)}  remaining {len(grid-marks)}  missed {len(marks-grid)}"
              f"  predicted {predicted}  actual {actual}")


if __name__ == "__main__":
    check()
    example()
