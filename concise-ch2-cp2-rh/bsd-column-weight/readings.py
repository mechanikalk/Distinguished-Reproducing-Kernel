"""Small exact checks of the weight argument. No proof inputs."""
from fractions import Fraction
from itertools import accumulate
from math import gcd, prod
from pathlib import Path
from runpy import run_path

base = run_path(str(Path(__file__).resolve().parents[1] / "bsd-general/readings.py"))
primes = base["PRIMES"]


def weight(row, cut):
    terms = [Fraction(0)] * len(row)
    for p in primes:
        if cut % p == 0:
            continue
        d = p
        while d < len(row):
            terms[d] = Fraction(max(0, -row[d]), d)
            d *= p
    return list(accumulate(terms))


def scans(a, b, cut):
    row = base["coefficients"](a, b)
    charges = weight(row, cut)
    kept = [x if gcd(i, cut) == 1 else 0 for i, x in enumerate(row)]
    total = list(accumulate(accumulate(kept)))
    scaled = [Fraction(x, i) if i else Fraction(0) for i, x in enumerate(kept)]
    mean = list(accumulate(accumulate(scaled)))
    magnitude = list(accumulate(map(abs, scaled)))
    harmonic = list(accumulate([0] + [Fraction(1, i) for i in range(1, len(row))]))
    k, checks = 0, 0
    for n in range(1, len(row)):
        k = max(k, (abs(total[n]) + n*n - 1)//(n*n))
        assert mean[n] <= 8*(k+1)*n*harmonic[n]
        if n % 2 == 0 and charges[n] < Fraction(1, 2):
            m = n//2
            assert m*magnitude[m] <= 4*mean[n]
            checks += 1
    return charges, total, checks


def zero_period(a, b, factors):
    """Use only the p² contributions, once per distinct prime."""
    mask = base["omitted"](a, b)
    unique = set(factors)
    assert all(p in primes and mask % p and base["count"](a, b, p) == p+1 for p in unique)
    s = prod(factors)
    m = s
    charge = Fraction(0)
    for p in unique:
        m = (m//p)*(p-1)
        trace = p + 1 - base["count"](a, b, p)
        square = trace*trace - p
        charge += Fraction(-square, p*p)
    assert s <= m + s*charge
    assert 2*m > s or 2*charge >= 1
    return s, m, charge


if __name__ == "__main__":
    for pair in base["SAMPLES"]:
        for cut in (1, 5*7*11, prod(p for p in primes if p < 50)):
            charges, total, checks = scans(*pair, cut)
            first = next((i for i, x in enumerate(charges) if 2*x >= 1), None)
            print(pair, "cut", cut, "first half through 1000", first,
                  "signed cut total at 1000", total[-1], "lower comparisons", checks)
    ps = []
    for p in primes:
        if base["omitted"](0, 1) % p and base["count"](0, 1, p) == p + 1:
            ps.append(p)
            s, m, charge = zero_period(0, 1, ps)
            if 2*m <= s:
                break
    print("Zero columns through", ps[-1], "number of distinct primes", len(ps))
    assert 2*m <= s
    assert zero_period(0, 1, ps+[5, 5]) == (25*s, 25*m, charge)
    print("Zero period for (0,1)", s, "survivors", m, "square weight", charge)
