"""Finite examples only. Lean reads no data from this file."""
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
from runpy import run_path

rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
general = rows["general"]
A, B = 0, 8
P, Q, U, V = (F(2), F(4)), (F(-7, 4), F(-13, 8)), (F(-2), F(0)), (F(1), F(3))
TANGENT = F(3, 2), F(1), (P, P, Q)
SECANT = F(1), F(2), (P, U, V)
WRONG_REPEAT = F(1), F(2), (P, P, U)
MISSES = F(2), F(0), tuple((F(x), F(2*x)) for x in (-1, 0, 1))


def mod(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


@lru_cache(None)
def totals(p, i):
    # Retain the complementary part of the previous layer before the next scan.
    row = list(rows["layers"](A, B)[i])
    d = 1
    while d < len(row):
        row[d] = 0
        d *= p
    return rows["totals"](rows["full"](row))


def sample(p, n, line, i=0):
    a, b, points = line
    assert general["omitted"](A, B) % p
    cells = [1+x+p*y for y in range(p) for x in range(p)
             if general["error"](A, B, x, y) % p == 0]
    assert len(cells)+1 == general["count"](A, B, p)
    T = n*(n+1)//2
    X = totals(p, i)[n]
    losses, remaining, errors = [], [], []
    for x, y in points:
        assert mod(a*x+b-y, p) == 0
        index = 1+mod(x, p)+p*mod(y, p)
        rest = [k for k in cells if k != index]
        losses.append(sum(cells)-sum(rest))
        remaining.append((len(rest), sum(rest)))
        errors.append((len(rest)+2)*(p-1)**i*X + p**(i+1)*T)
    return dict(p=p, n=n, base=(len(cells), sum(cells)), remaining=remaining,
                losses=losses, balance=(sum(losses)-mod(a*a+3, p)) % p == 0,
                exact=sum(x for x, _ in points) == a*a and
                all(general["error"](A, B, x, y) == 0 for x, y in points),
                X=X, T=T, errors=errors, passes=[8*abs(u) <= T for u in errors])


def verify():
    for p in (11, 13, 17, 19, 23, 29, 31, 37, 41):
        for line in (TANGENT, SECANT):
            result = sample(p, 35, line)
            assert result["exact"] and result["balance"]
            assert all(result["losses"]) and len(set(result["errors"])) == 1
    # Check the congruence and the necessary inequality using the same
    # signed rows, including both a real deletion and an unchanged count.
    checked = hits = 0
    for a, b in (*rows["CURVES"], (25, 67)):
        for p in rows["PRIMES"][:18]:
            if general["omitted"](a, b) % p == 0:
                continue
            count = general["count"](a, b, p)
            for i in (1, 2, 3):
                row = list(rows["layers"](a, b)[i])
                d = 1
                while d < len(row):
                    row[d] = 0
                    d *= p
                for n, X in enumerate(rows["totals"](rows["full"](row))[1:], 1):
                    T = n*(n+1)//2
                    for N in (count, count+1):
                        residual = N*(p-1)**i*X + p**(i+1)*T
                        assert (residual-T) % (p-1) == 0
                        if 8*abs(residual) <= T:
                            assert 8*(p-1) <= 9*T
                            hits += 1
                        checked += 1
    return checked, hits


if __name__ == "__main__":
    print("y² = x³ + 8. Each deletion starts from the same grid.")
    for label, line, p, n in (("Repeated input", TANGENT, 11, 35),
                               ("Secant", SECANT, 11, 35),
                               ("Wrong multiplicity", WRONG_REPEAT, 11, 35),
                               ("Same line earlier", SECANT, 11, 34),
                               ("Three misses at a small prime", MISSES, 7, 54)):
        print(label, sample(p, n, line))
    print("Positive previous depths. Sample count and passing count", verify())
