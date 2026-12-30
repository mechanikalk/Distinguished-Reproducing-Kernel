"""Check the individual groups, two depths and signed changes by enumeration."""
from math import isqrt
from pathlib import Path
from runpy import run_path

grid = run_path(str(Path(__file__).resolve().parents[1] / "bsd-square-grids/readings.py"))
rows, spacing = grid["rows"], grid["spacing"]
LIMIT, PRIMES = grid["LIMIT"], grid["PRIMES"]


def check(curve, i, r, n):
    assert 0 <= n <= r*r <= LIMIT
    g, h = rows["layers"](*curve)[i:i+2]
    # Compute each spacing directly from G. Independently apply it to DG.
    values = [0] + [spacing(g, n, d) for d in range(1, n+1)]
    groups = {p: sum(values[p::p]) for p in PRIMES if r < p <= n}
    for p in range(1, n+1):
        assert sum(values[p::p]) == spacing(h, n, p)
    missing = set()
    for p in groups:
        for d in range(p, n+1, p):
            assert d not in missing
            missing.add(d)
    inside = sum(x for d, x in enumerate(values) if d not in missing)
    outside = sum(values[d] for d in missing)
    mag = sum(abs(x) for x in groups.values())
    total = rows["totals"](h[:n+1])[-1]
    assert total == inside + outside
    assert outside == sum(groups.values()) and abs(outside) <= mag
    before = sum((p-g[p])*x for p, x in groups.items())
    after = sum((p-h[p])*x for p, x in groups.items())
    assert before == after + outside
    prime = sum(values[p] for p in groups)
    return total, inside, outside, mag, prime, outside-prime, before, after


def recover(curve, i, p, m):
    r = p - 1
    n = p*m
    assert p in PRIMES and 0 < m < r and n <= r*r <= LIMIT
    g, h = rows["layers"](*curve)[i:i+2]
    primes = [q for q in PRIMES if r < q <= n]
    assert [q for q in primes if n % q == 0] == [p]

    def change(cofactor, k):
        before = sum((q - g[q])*spacing(cofactor, k, q) for q in primes if q <= k)
        after = sum((q - h[q])*spacing(cofactor, k, q) for q in primes if q <= k)
        return before - after

    # Check all three consecutive prefix values against the original
    # spacings. Retain the same weights and alter only one cofactor.
    trial = list(h)
    trial[m] += 1
    values = [change(h, k) for k in range(n-2, n+1)]
    changed = [change(trial, k) for k in range(n-2, n+1)]
    assert values == [check(curve, i, r, k)[2] for k in range(n-2, n+1)]
    assert changed == [values[0], values[1], values[2] + 1]
    assert values[2] - 2*values[1] + values[0] == h[m]
    return values, h[m]


if __name__ == "__main__":
    # Composite spacings can change the signed sum. Distinct prime
    # groups can also have opposite signs even on one returned square.
    assert check((-1, 1), 0, 10, 100) == (-80, -1965, 1885, 1885, 734, 1151, 57322, 55437)
    g, h = rows["layers"](-7, 10)[:2]
    group = sum(spacing(g, 220, d) for d in range(17, 221, 17))
    assert group == spacing(h, 220, 17) == 17 * rows["totals"](h)[12] == -34
    sample = check((-7, 10), 0, 16, 220)
    assert sample == (-3367, -9989, 6622, 6690, 894, 5728, 492223, 485601)
    assert abs(sample[2]) < sample[3]
    print("A=-7 B=10 i=0 r=16 n=220   group(17), signed, magnitude", group, *sample[2:4])
    print("A=-1 B=1 i=0 p=11 m=7   prefixes, recovered", *recover((-1, 1), 0, 11, 7))
    cases = terms = recovered = 0
    for curve in rows["CURVES"]:
        for i in rows["DEPTHS"]:
            for p in PRIMES:
                if (p-1)**2 <= LIMIT:
                    for m in range(1, p-1):
                        recover(curve, i, p, m)
                        recovered += 1
            for r in range(1, isqrt(LIMIT)+1):
                for n in sorted({0, r, r*r//2, r*r-1, r*r}):
                    check(curve, i, r, n)
                    cases += 1
                    terms += n
    print(recovered, "cofactors recovered and one-entry changes detected")
    print(cases, "splits,", terms, "individual groups checked")
    print("A B i r   T   smooth  outside  magnitude  prime  composite   before   after")
    for curve in rows["CURVES"]:
        for i in rows["DEPTHS"]:
            for r in (10, 30):
                print(*curve, i, r, *check(curve, i, r, r*r))
