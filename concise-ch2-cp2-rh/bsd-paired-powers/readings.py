"""Finite integer checks. All rows start from the original recurrence."""
from itertools import accumulate
from math import isqrt
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent.parent
scans = run_path(str(ROOT / "bsd-intersections/readings.py"))
marks = run_path(str(ROOT / "bsd-removal/readings.py"))
general = scans["general"]


def column(a, b, p, height, omit=False):
    """Same two-variable update as coefficients, then actual divisor passes."""
    u = v = 1
    z = -general["count"](a, b, p)
    vals = [1]
    for _ in range(height):
        v += z*u
        u = p*u + v
        vals.append(0 if omit or not general["omitted"](a, b) % p else u)
    for _ in range(10):
        yield vals
        vals = list(accumulate(vals))


def longer_scan(verbose):
    """Reach the k=1 cutoff with the full double sum on the marked curve."""
    p, J = 11, 2
    d = p*p
    start, stop = 2*d*d, 30000
    # Run an isolated copy of the same finite coefficient computation.
    sample = run_path(str(ROOT / "bsd-general/readings.py"))
    coeff = sample["coefficients"]
    env = coeff.__wrapped__.__globals__
    env.update(LIMIT=stop, PRIMES=[p for p in range(2, stop+1)
                                  if all(p % i for i in range(2, isqrt(p)+1))])
    row = coeff(*marks["CURVE"])
    checks = 0
    for i in range(J+1):
        assert row[:1001] == scans["layers"](*marks["CURVE"])[i]
        signed = scans["totals"](row)
        unsigned = scans["totals"](map(abs, row))
        for n in range(1, stop//d+1):
            assert row[n]*row[n*d] <= 0 and abs(row[n]) <= abs(row[n*d])
        for m in range(start, stop+1):
            assert unsigned[m] - abs(signed[m]) >= m*abs(row[d]) >= m*J*J
            checks += 1
        if verbose:
            print("k=1 depth", i, "G(121)", row[d], "m", start,
                  "loss", unsigned[start] - abs(signed[start]), "signed", signed[start])
        if i < J:
            row = scans["full"](row)
    return checks


def check(verbose=False):
    counts = dict(paired=0, flips=0, losses=0, powers=0, insertions=0)
    for a, b in (marks["CURVE"], (0, 8), (-1, 0), (-1, 1)):
        rows = scans["layers"](a, b)
        mask = general["omitted"](a, b)
        for p in (5, 11, 17, 23, 83):
            if not mask % p:
                continue
            trace = rows[0][p]
            J = {5: 1, 11: 2, 17: 2, 23: 3, 83: 6}[p]
            left = column(a, b, p, 40)
            right = column(a, b, 2, 40)
            deleted = column(a, b, p, 40, omit=True)
            for depth, (col, ref, aux) in enumerate(zip(left, right, deleted)):
                assert ref == aux and aux[0] == 1 and aux[2] >= 0
                if depth < len(rows):
                    for k, value in enumerate(col):
                        if p**k >= len(rows[depth]):
                            break
                        assert value == rows[depth][p**k]
                for k in range(len(col)-2):
                    assert col[k+2] + p*col[k] == trace*col[k+1] + ref[k+2]
                    counts["paired"] += 1
                if trace or depth > J or J < 2:
                    continue
                assert p >= 2*J*J
                for k, v in enumerate(col[::2]):
                    assert (-1)**k*v >= J**(2*k)
                    counts["powers"] += 1
                row = rows[depth]
                d = p*p
                for n in range(1, len(row)):
                    if n*d >= len(row):
                        break
                    assert row[n]*row[d*n] <= 0 and abs(row[n]) <= abs(row[d*n])
                    counts["flips"] += 1
                signed = scans["totals"](row)
                unsigned = scans["totals"](map(abs, row))
                for m in range(2*d, len(row)):
                    assert unsigned[m] - abs(signed[m]) >= m
                    counts["losses"] += 1
                if verbose and (a, b) == marks["CURVE"] and p == 11:
                    print("depth", depth, "prime", p, "m", len(row)-1,
                          "unsigned", unsigned[-1], "loss", unsigned[-1]-abs(signed[-1]),
                          "signed", signed[-1])

    p = 11
    rows = scans["layers"](*marks["CURVE"])
    totals = [scans["totals"](row) for row in rows[:3]]
    jumps = [T[p] - 2*T[p-1] + T[p-2] for T in totals]
    P, Q = marks["P"], marks["Q"]
    third = marks["tangent"](*P)
    sums = []
    for name, second in (("Q", Q), ("tangent(P)", third)):
        remaining = marks["grid"](p)
        positions = [sum(remaining)]
        for i, pt in enumerate((P, second)):
            cell = marks["cell"](pt, p)
            assert cell in remaining and len(remaining) + jumps[i] == p
            remaining.remove(cell)
            positions.append(sum(remaining))
            assert positions[-1] + cell == positions[-2]
            assert len(remaining) + jumps[i+1] == p and jumps[i]+1 == jumps[i+1]
            counts["insertions"] += 1
        sums.append(positions[-1])
        if verbose:
            print("P then", name, "positions", positions, "jumps", jumps)
    assert sums[0] != sums[1]
    counts["longer"] = longer_scan(verbose)
    assert all(counts.values())
    if verbose:
        print(counts)
    return counts


if __name__ == "__main__":
    check(True)
