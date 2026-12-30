"""Finite arithmetic diagnostics. The Lean sources read no output from this file."""

from collections import Counter
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
N = scans["LIMIT"]
power = {}
for p in scans["PRIMES"]:
    d = p
    while d <= N:
        power[d] = p
        d *= p

# The same integer clears the harmonic and the three-factor readings.
L = lcm(*(d*(d+1)*(d+2) for d in range(1, N+1)))


def prefix(row, t, counts):
    total = plain = signed = positive = size = charge = mean = central = 0
    for n in range(1, N+1):
        f = row[n] if gcd(n, t) == 1 else 0
        plain += f
        total += plain
        weight = (L//n)*f
        signed += weight
        positive += max(0, weight)
        size += abs(weight)
        if n in power:
            charge += max(0, -weight)
        assert size + signed == 2*positive
        assert 0 <= L*(positive - signed) <= positive*charge
        if 2*charge < L:
            assert 0 <= size <= 4*signed
            counts["small charge"] += 1
        else:
            counts["half unit"] += 1
        mean += signed
        central += (L//(n*(n+1)*(n+2)))*total
        assert (n+2)*mean == 2*(n+1)*(n+2)*central + L*total
        counts["prefix"] += 1


def compare(rows, t, k, counts):
    # A column can enter late. When it enters, the earlier row must
    # include all its previous powers, even those before the first hit.
    cols = [Counter() for _ in rows]
    for n in sorted(power):
        p = power[n]
        if t % p == 0:
            continue
        assert k <= p
        for i, row in enumerate(rows):
            term = (L//n)*max(0, -row[n])
            cols[i][p] += term
            if i:
                assert row[n] == rows[i-1][n] + row[n//p]
                if term > (L//n)*max(0, -rows[i-1][n]):
                    assert n != p and row[n//p] < 0
                    counts["increase"] += 1
        for i, col in enumerate(cols):
            active = [q for q, value in col.items() if value]
            terminal = sum(col.values())
            for j in range(max(0, i-k), i+1):
                filtered = sum(cols[j][q] for q in active)
                assert (k-i+j)*terminal <= k*filtered
                assert all(cols[j][q] > 0 for q in active)
                counts["comparison"] += 1
                if 0 < filtered < sum(cols[j].values()) and i-j < k:
                    counts["restricted"] += 1


def probes():
    """A passing negative column and then a rejecting one for a fixed pair."""
    rows = scans["layers"](0, 8)
    x, y = 3, 4
    err = x**3 + 8 - y*y
    assert err == 19
    for p in (19, 367):
        assert rows[0][p] < 0 and rows[1][p] < 0
        assert ((err*err) % p == 0) == (p == 19)
        for a in range(-10, 11):
            for b in range(-10, 11):
                z = a**3 + 8 - b*b
                if z*z < p:
                    assert (z*z % p == 0) == (z == 0)
    assert 367 > err*err
    return [(p, rows[0][p], rows[1][p], err*err % p == 0) for p in (19, 367)]


def check():
    probes()
    counts = Counter()
    for A, B in scans["CURVES"]:
        rows = scans["layers"](A, B)
        for t, k in ((1, 2), (6, 5), (210, 11), (2310, 13)):
            for row in rows:
                prefix(row, t, counts)
            compare(rows, t, k, counts)
    assert all(counts[name] for name in ("small charge", "half unit", "increase", "restricted"))
    return dict(counts)


if __name__ == "__main__":
    print("Curves", scans["CURVES"], "endpoints through", N, "depths 0 to 8")
    print("Exclusion and lower bound", (1, 2), (6, 5), (210, 11), (2310, 13))
    print("Pair (3,4) on test A=0, B=8, columns (p, G0, G1, accepted)", probes())
    print(check())
