"""Finite checks on the original grid coefficients. No data go to Lean."""
from collections import defaultdict
from itertools import accumulate
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))


def source(n, q):
    """Return m with m | u iff n | u² q^i for some i."""
    m = 1
    for p in base["PRIMES"]:
        if p > n:
            break
        exponent = 0
        while n % p == 0:
            exponent += 1
            n //= p
        if p != q:
            m *= p**((exponent + 1)//2)
    assert n == 1
    return m


def blocks(m, q, cutoff):
    """Construct the two disjoint branches for every full prime power."""
    if m == 1:
        k = 1
        while k <= cutoff:
            yield k
            k *= q
        return
    p = next(p for p in base["PRIMES"] if m % p == 0)
    assert p != q
    d = 1
    while m % p == 0:
        m //= p
        d *= p
    for c in (d*d//p, d*d):
        for i in blocks(m, q, cutoff//c):
            assert i % p
            yield c*i


def first_marks():
    """Two actual points of y²=x³+8. Only compare the first grid observations."""
    p = 11
    cells = {1+x+p*y for x in range(p) for y in range(p)
             if base["error"](0, 8, x, y) % p == 0}
    assert len(cells) == p-base["coefficients"](0, 8)[p]
    result = []
    for x, y in ((base["F"](-7, 4), base["F"](13, 8)), (-2, 0)):
        assert base["error"](0, 8, x, y) == 0
        rx, ry = (v.numerator * pow(v.denominator, -1, p) % p for v in (x, y))
        removed = 1 + rx + p*ry
        assert removed in cells
        rest = cells - {removed}
        result.append((removed, len(rest), sum(rest)))
    return result


def check(a, b, t, q):
    h = base["omitted"](a, b)
    assert h and q in base["PRIMES"] and q > 2 and h*t % q
    f = base["coefficients"](a, b)
    end = len(f)-1
    by_index = defaultdict(list)
    for n in range(1, end+1):
        m = source(n, q)
        by_index[m].append(n)
        assert (gcd(n, t) == 1) == (gcd(m, t) == 1)
        # Strip all q powers before running the original square test.
        c = n
        while c % q == 0:
            c //= q
        assert all((u % m == 0) == (u*u % c == 0) for u in range(41))

    unit = by_index[1]
    # Use the smallest constant sufficient on this finite unit column only.
    ell = max((z+mass**2-1)//mass**2 for z in range(1, end+1)
              for mass in (sum(abs(f[n]) for n in unit if n <= z),))
    tests = 0
    for m, entries in by_index.items():
        assert entries == sorted(blocks(m, q, end))
        if gcd(m, h*t) != 1:
            continue
        for n in range(m*m, end+1, m*m):
            u = sum(abs(f[j]) for j in entries if j <= n)
            assert n <= ell*u*u
            tests += 1

    def total(row):
        return tuple(accumulate(accumulate(row)))

    row = [x if gcd(n, t) == 1 else 0 for n, x in enumerate(f)]
    signed = total(row)
    absolute = total(map(abs, row))
    pos = total(max(x, 0) for x in row)
    neg = total(max(-x, 0) for x in row)
    first = next((n for n, x in enumerate(row) if x < 0), end+1)
    for n in range(1, end+1):
        assert signed[n] == pos[n]-neg[n]
        assert absolute[n]-abs(signed[n]) == 2*min(pos[n], neg[n])
        assert (n >= first) == (absolute[n] > abs(signed[n]))
    return tests, ell, first, signed[end], absolute[end], 2*min(pos[end], neg[end])


if __name__ == "__main__":
    print("Finite checks through", base["LIMIT"], "using coefficients from bsd-general")
    print("A B t q  blocks_checked finite_unit_constant first_negative signed_total absolute_total loss")
    for a, b in (*base["SAMPLES"], (0, 8)):
        for t in (1, 35):
            q = next(p for p in base["PRIMES"] if p > 2 and base["omitted"](a, b)*t % p)
            print(a, b, t, q, *check(a, b, t, q))
    f = base["coefficients"](0, 8)
    m, q = 7, 5
    indices = sorted(blocks(m, q, base["LIMIT"]))
    print("A=0 B=8 m=7 q=5", [(n, f[n]) for n in indices])
    print("p=11 (position removed, remaining count, remaining position sum)", first_marks())
    print("All finite checks passed. No inference about a limiting rank.")
