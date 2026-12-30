"""Finite diagnostics. The Lean proofs do not read these values."""
from itertools import accumulate
from math import gcd, prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))


def totals(row, t=1):
    return tuple(accumulate(accumulate(
        x if gcd(t, j) == 1 else 0 for j, x in enumerate(row))))


def columns(a, b):
    row = base["coefficients"](a, b)
    h = base["omitted"](a, b)
    blank = [p for p in base["PRIMES"] if h % p and not row[p]
             and 2*p*p <= base["LIMIT"]+1]
    checks = 0
    for p in blank:
        assert row[p*p] == -p
        for t in (1, 2, 3, 5, 7, 11, 35):
            if t % p == 0:
                continue
            old, new = totals(row, t), totals(row, p*t)
            for j in range(2, (len(row))//(p*p)+1):
                n = j*p*p-1
                assert new[n] == old[n] + p**3 * old[j-1]
                checks += 1
    return blank, checks


def ratio(ps):
    if not all(p in base["PRIMES"] for p in ps):
        raise ValueError("Only primes may enter the period")
    t = prod(ps)
    gain, count = t, t
    for p in set(ps):
        gain = gain//p * (p+1)
        count = count//p * (p-1)
    assert t**3 <= count * gain**2
    return t, count, gain


def read(a, b, i, m, n):
    row = tuple(base["layers"](a, b))[i]
    signed = totals(row)[n]
    absolute = totals(tuple(map(abs, row)))[n]
    assert signed == sum((n+1-j)*row[j] for j in range(1, n+1))
    assert absolute == sum((n+1-j)*abs(row[j]) for j in range(1, n+1))
    return signed, m*abs(signed), absolute, n*n


if __name__ == "__main__":
    for pair in [(0, 8), (-1, 0), (1, 1), (-5, 6)]:
        blank, count = columns(*pair)
        print(pair, "zero primes with aligned endpoints", blank, "identities checked", count)
    print("A B depth multiplier n T m|T| magnitude n²")
    for sample in [(0, 8, 0, 30, 505), (0, 8, 1, 20, 110), (-1, 1, 0, 20, 330)]:
        print(*sample, *read(*sample))
