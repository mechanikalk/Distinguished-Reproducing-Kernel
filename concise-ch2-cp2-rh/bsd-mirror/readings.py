"""Small exact checks against the original signed row. Lean reads none of these values."""
from fractions import Fraction
from itertools import accumulate
from math import gcd, prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))


def check(a, b, exclusion, n):
    """Evaluate both inequalities at a small common cutoff."""
    if (a and b) or not (a or b) or not (1 <= n <= base["LIMIT"]) or exclusion < 1:
        raise ValueError("Use a nonsingular axis equation and a positive in-range cutoff")
    modulus = 3 if a == 0 else 4
    h = base["omitted"](a, b)
    row = base["coefficients"](a, b)
    t = h * exclusion
    blanks = [p for p in base["PRIMES"] if p <= n and t % p and not row[p]]
    for p in base["PRIMES"]:
        if p <= n and t % p and p % modulus != 1:
            assert p in blanks
    s = prod(blanks)
    ratio = Fraction(prod(p-1 for p in blanks), s)
    before = {j for j in range(1, n+1) if gcd(t, j) == 1}
    after = {j for j in before if gcd(s, j) == 1}
    x = sum(Fraction(1, j) for j in before)
    y = sum(Fraction(1, j) for j in after)
    d = 2
    rest = t
    for p in base["PRIMES"]:
        if rest % p:
            continue
        if modulus % p:
            d *= p
        while rest % p == 0:
            rest //= p
    d *= rest
    if d % modulus != 2:
        d *= d // 2
    assert d % modulus == 2 and all(j % modulus == 1 for j in after)
    assert {j-d for j in after if j > d} <= before - after
    assert ratio*x <= y and 2*y <= x+d
    squares = [p for p in blanks if p*p <= n]
    assert all(row[p*p] == -p for p in squares)
    weight = sum((Fraction(-row[p*p], p*p) for p in squares), Fraction(0))
    layer = list(base["layers"](a, b))[1]
    signed = list(accumulate(accumulate(layer)))[n]
    return squares, weight, signed


if __name__ == "__main__":
    for a, b in [(0, 8), (-1, 0), (0, 1), (2, 0)]:
        for t in [1, 5, 7, 35]:
            print(a, b, t, *check(a, b, t, 1000))
