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
CASES = {(0, 8): (7, 13), (-1, 1): (5, 7, 11), (-7, 10): (7, 11)}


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


def select(row, u, keep):
    return [x if (i % u == 0) == keep else 0 for i, x in enumerate(row)]


def max_ratio(totals, m):
    return max(Fraction(abs(totals[i]), i*i) for i in range(1, m+1))


def check(a, b, primes):
    coeff = reader["coefficients"](a, b)
    factors = [Fraction(abs(coeff[p])+1, p) for p in primes]
    assert all(reader["omitted"](a, b) % p and p in reader["PRIMES"] for p in primes)
    assert len(set(primes)) == len(primes) and max(factors) < 1
    U = prod(primes)
    print(f"A={a}, B={b}, factors={primes}, readings={tuple(coeff[p] for p in primes)}")
    # Filtering must precede every divisor pass.
    rows = {}
    for order in permutations(primes):
        u = 1
        for p in (1, *order):
            u *= p
            if u not in rows:
                rows[u] = select(coeff, u, True)
    remainder = select(coeff, U, False)
    for depth in range(4):
        totals = {u: scan(row) for u, row in rows.items()}
        rest = scan(remainder)
        base, part = totals[1], totals[U]
        assert all(x == y+z for x, y, z in zip(base, rest, part))
        if depth:
            assert rows[U] != select(rows[1], U, True)
        for order in permutations(primes):
            u = 1
            for p in order:
                first, second = stride(rows[u], p), stride(rows[u], p*p)
                assert all(z+p*y == coeff[p]*x for z, x, y in zip(totals[u*p], first, second))
                u *= p
        # A sample bound computed only from the actual primes in this tuple.
        for m in range(1, LIMIT//U+1):
            assert max_ratio(part, U*m) <= prod(factors)*max_ratio(base, m)
        print(f"  depth {depth} at {LIMIT}    total {base[-1]}    intersection {part[-1]}    remainder {rest[-1]}")
        remainder = divide(remainder)
        rows = {u: divide(row) for u, row in rows.items()}


def corners():
    # A finite count only. No independence hypothesis is decided here.
    for p in (7, 13, 37):
        cells = {(x, y) for x in range(p) for y in range(p) if (x**3+8-y*y) % p == 0}
        assert (2, 4) in cells
        before, after = len(cells), len(cells - {(2, 4)})
        a = reader["coefficients"](0, 8)[p]
        assert before+1 == after+2 == p+1-a
        print(f"p={p}    remaining {before} then {after}    corners 1 then 2    a_p={a}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the finite comparisons are checked.")
    corners()
    for eq, primes in CASES.items():
        check(*eq, primes)
    print(f"Verified both strides and the split through {LIMIT}, all factor orders, four depths.")
