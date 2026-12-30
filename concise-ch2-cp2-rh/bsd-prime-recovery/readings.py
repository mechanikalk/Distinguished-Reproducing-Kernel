"""Finite cross-checks using the unmodified bsd-general coefficient reader.

No data from this file is consumed by the Lean proofs.
"""
from fractions import Fraction
from itertools import accumulate, permutations
from math import prod
from pathlib import Path
from runpy import run_path

reader = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
LIMIT = reader["LIMIT"]
CASES = {(-3, -4): (5, 7), (-2, 3): (5, 7), (0, 1): (5, 7), (-1, 2): (5, 7), (-1, 1): (5, 7, 11)}


def scan(row):
    return list(accumulate(accumulate(row)))


def divide(row):
    out = [0] * len(row)
    for i in range(1, len(row)):
        for j in range(i, len(row), i):
            out[j] += row[i]
    return out


def stride(row, p):
    return scan([row[i // p] if i % p == 0 else 0 for i in range(len(row))])


def select(row, u):
    return [x if i % u == 0 else 0 for i, x in enumerate(row)]


def max_ratio(totals, m):
    return max(Fraction(abs(totals[i]), i*i) for i in range(1, m+1))


def check(a, b, primes):
    coeff = reader["coefficients"](a, b)
    assert all(reader["omitted"](a, b) % p and p in reader["PRIMES"] for p in primes)
    assert len(set(primes)) == len(primes)
    factors = {p: p*p if abs(coeff[p]) == 1 else p for p in primes}
    cost = {p: p if factors[p] == p*p else abs(coeff[p])+1 for p in primes}
    assert all(cost[p] < factors[p] for p in primes)
    u, v = prod(primes), prod(factors.values())
    assert v % u == 0 and u*u % v == 0
    print(f"A={a}, B={b}, primes={primes}, readings={tuple(coeff[p] for p in primes)}, u={u}, v={v}")
    rows, steps = {1: list(coeff)}, set()
    for order in permutations(primes):
        old = 1
        for p in order:
            new = old * factors[p]
            steps.add((old, p, new))
            rows.setdefault(new, select(coeff, new))
            old = new
        assert old == v
    assert any(rows[v])
    for depth in range(5):
        totals = {w: scan(row) for w, row in rows.items()}
        for old, p, new in steps:
            q, t = factors[p], coeff[p]
            sign, mult = (t, t*(1-p)) if q == p*p else (1, t)
            assert (mult == 0 or abs(mult) >= 2) and abs(mult)+1 == cost[p]
            left, lower = stride(rows[old], q), stride(rows[old], q*p)
            assert all(z == sign*(mult*x - p*y) for z, x, y in zip(totals[new], left, lower))
            # Exact prefix maxima, including endpoints between multiples.
            peak, bound = Fraction(), Fraction()
            for n in range(1, LIMIT+1):
                if n % q == 0:
                    m = n // q
                    peak = max(peak, Fraction(abs(totals[old][m]), m*m))
                    bound = peak * Fraction(cost[p], q)
                assert abs(totals[new][n]) <= n*n*bound
        m = LIMIT // v
        if m:
            assert max_ratio(totals[v], v*m) <= max_ratio(totals[1], m)*Fraction(prod(cost.values()), v)
        print(f"  depth={depth}, original={totals[1][-1]}, restricted={totals[v][-1]}")
        if depth != 4:
            rows = {w: divide(row) for w, row in rows.items()}


def compare_marks():
    """Specialize the separate BMkResult example at k = 1 and p = 7."""
    a, b, p = 5, 0, 7
    assert reader["omitted"](a, b) % p
    marks = [(Fraction(0), Fraction(0)), (Fraction(1, 4), Fraction(9, 8))]
    cells = {1+x+p*y for x in range(p) for y in range(p) if reader["error"](a, b, x, y) % p == 0}
    assert len(cells) == reader["count"](a, b, p) - 1 == 7
    first = divide(reader["coefficients"](a, b))
    sums = []
    for x, y in marks:
        assert reader["error"](a, b, x, y) == 0
        i, j = [t.numerator * pow(t.denominator, -1, p) % p for t in (x, y)]
        index = 1+i+p*j
        assert index in cells
        left = cells - {index}
        assert len(left) == p - first[p] == 6
        sums.append(sum(left))
        print(f"Mark ({x}, {y}) at p={p} has index {index}, leaves {len(left)} cells, "
              f"index sum {sum(left)}, first-pass value {first[p]}.")
    assert sums[0] != sums[1]


if __name__ == "__main__":
    compare_marks()
    for case, primes in CASES.items():
        check(*case, primes)
    print(f"All endpoints through {LIMIT}, all orders, depths 0 through 4. Finite tests only.")
