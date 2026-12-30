"""Exact finite checks for BCeBalance, BCeFit and BCeGate. No input to Lean."""

from fractions import Fraction as F
from itertools import accumulate, count, islice
from math import gcd, isqrt
from pathlib import Path
from runpy import run_path


uniform = run_path(str(Path(__file__).resolve().parents[1] / "bsd-uniform-loss/readings.py"))
reader = uniform["reader"]


def retained(a, b, r):
    h = reader["omitted"](a, b)
    bound = 2*(r**3+r**4)
    assert h and max(abs(a), abs(b)) <= r and max(r, 2*r*r) <= bound
    for p in count(bound+1):
        if h % p and all(p % d for d in range(2, isqrt(p)+1)):
            yield p


def totals(a, b, limit):
    """Evaluate all original entries, then each divisor pass and both running sums."""
    row = [0] + [uniform["value"](a, b, 0, m) for m in range(1, limit+1)]
    for original in reader["layers"](a, b):
        assert tuple(row[:len(original)]) == original[:limit+1]
        yield list(accumulate(accumulate(row)))
        nxt = [0]*(limit+1)
        for d in range(1, limit+1):
            for m in range(d, limit+1, d):
                nxt[m] += row[d]
        row = nxt


def grid(a, b, p):
    """Enumerate actual affine hits by grouping the y rows with the same square."""
    roots = {}
    for y in range(p):
        roots.setdefault(y*y % p, []).append(y)
    return {1+x+p*y for x in range(p) for y in roots.get((x**3+a*x+b) % p, ())}


def residue(x, p):
    return x.numerator * pow(x.denominator, -1, p) % p


def gate_codes(n, r, p):
    """Scan common denominators and signed numerators, including repeated codes.
    The reduced numerator of n*x must be prime to n for BPoAt n n x.
    """
    marked = set()
    for d in range(1, r+1):
        inv = pow(d, -1, p)
        for u in range(-r, r+1):
            if (n*u // gcd(n*u, d)) % n:
                for v in range(-r, r+1):
                    marked.add(1 + (u*inv % p) + p*(v*inv % p))
    return marked


def check(a, b, r, primes, scans):
    box = {(F(u, d), F(v, d)) for d in range(1, r+1)
           for u in range(-r, r+1) for v in range(-r, r+1)}
    points = {(x, y) for x, y in box if not reader["error"](a, b, x, y)}
    gates = {n: {(x, y) for x, y in box if x.denominator % n == 0} for n in (2, 3)}
    families = [set(), points, box, *gates.values()]
    if (a, b, r) == (-1, 1, 8):
        hit, miss = (F(1, 4), F(7, 8)), (F(1, 4), F(6, 8))
        assert gates[2] & points == {hit, (F(1, 4), F(-7, 8))}
        assert miss in gates[2] - points
        families.extend([{hit}, {miss}, {hit, miss}])
    for p in primes:
        cells = {(x, y): 1+residue(x, p)+p*residue(y, p) for x, y in box}
        assert len(set(cells.values())) == len(box)
        hits = grid(a, b, p)
        assert {pair for pair in box if cells[pair] in hits} == points
        for n, gate in gates.items():
            assert gate_codes(n, r, p) == {cells[pair] for pair in gate}
        jumps = [T[p] - 2*T[p-1] + T[p-2] for T in scans]
        for family in families:
            marks = {cells[pair] for pair in family}
            left, misses = len(hits - marks), len(marks - hits)
            tally = len(hits & marks)
            assert tally == len(family & points)
            for depth, jump in enumerate(jumps):
                k = len(family)
                assert left + jump + k == p + depth + misses
                assert (left + jump + k == p + depth) == (family <= points)
                assert p + depth - left - jump == tally
        print(f"A={a}, B={b}, r={r}, p={p}, affine hits={len(hits)}, jumps={jumps}")
    for n, gate in gates.items():
        print(f"  Pole {n}, distinct pairs={len(gate)}, hits={len(gate & points)}")
    return len(primes)*len(families)*len(scans)


if __name__ == "__main__":
    checks = 0
    for a, b, radii in [(-1, 1, (1, 2, 3, 8)), (2, -1, (2, 3))]:
        samples = {r: tuple(islice(retained(a, b, r), 2)) for r in radii}
        scans = list(totals(a, b, max(max(pair) for pair in samples.values())))
        for r, primes in samples.items():
            checks += check(a, b, r, primes, scans)
    print(f"{checks} balance and fit checks across depths 0 to 4")
