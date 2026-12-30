"""Small checks of the existing rows, separate from the kernel proof."""
from fractions import Fraction
from math import lcm
from pathlib import Path
from runpy import run_path

previous = run_path(str(Path(__file__).resolve().parents[1] / "bsd-sign-return/readings.py"))
base, reader = previous["base"], previous["reader"]
curve = previous["CURVE"]


def compare(a, b, j, n, t=1):
    if not (j > 0 and t > 0 and 0 < n and n*n <= base["LIMIT"]):
        raise ValueError("Choose a positive layer, exclusion and a covered endpoint")
    before, after = reader["layers"](a, b)[j-1:j+1]
    m = n*n
    clearing = lcm(*range(1, m+1))
    mask = base["omitted"](a, b)
    exclusion = mask * t * lcm(*range(1, 2*j+1))
    first = last = error = tail = 0
    used = set()
    for p in base["PRIMES"]:
        if p > m or exclusion % p == 0:
            continue
        d, omitted = p, 2
        while d <= m:
            amount = (clearing // d)*max(0, -after[d])
            last += amount
            if d <= n:
                nxt = d*p
                assert nxt <= m and nxt not in used and clearing % nxt == 0
                used.add(nxt)
                old = (clearing // d)*max(0, -before[d])
                more = (clearing // nxt)*max(0, -after[nxt])
                pay = (clearing // nxt)*after[2*omitted]
                assert p*before[d] == (p-base["coefficients"](a, b)[p])*after[d] + after[nxt]-after[2*omitted]
                assert old <= 2*amount + more + pay
                first += old
                error += pay
                tail += more
            d *= p
            omitted *= 2
    assert tail <= last and 0 <= error <= j*clearing
    assert first <= 3*last + error <= 3*last + j*clearing
    return tuple(Fraction(v, clearing) for v in (first, last, error))


def sample():
    cases = 0
    for a, b in [curve, *base["SAMPLES"], (0, 8), (-7, 10)]:
        for j in range(1, 6):
            for n in (1, 3, 8, 17, 31):
                for t in (1, 5*7*11):
                    compare(a, b, j, n, t)
                    cases += 1
    return cases


def totals():
    for j, g in enumerate(reader["layers"](*curve)[:5]):
        t = reader["totals"](g)
        diff = t[307] - 2*t[306] + t[305]
        assert diff == g[307] == j-1
        yield j, diff, t[307], t[1000]


if __name__ == "__main__":
    print("Exact comparisons on the full divisor scans", sample())
    print("Extra column and sum checks", *previous["transfers"]())
    print("Equation", curve, "n=31 and m=961")
    for j in range(1, 5):
        x, y, r = compare(*curve, j, 31)
        print("depth", j, "earlier", x, "later rounded", round(float(y), 6),
              "omitted rounded", round(float(r), 6))
    print("Depth, entry at 307, signed totals through 307 and 1000")
    for row in totals():
        print(*row)
