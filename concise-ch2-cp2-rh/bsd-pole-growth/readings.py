"""Finite checks of the marked prime grids and the signed gap. No input to Lean."""

from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
cells = run_path(str(ROOT / "bsd-cell-return/readings.py"))
scans = run_path(str(ROOT / "bsd-grid-rate/readings.py"))
reader = cells["reader"]
divisor, totals = scans["divisor"], scans["totals"]
LIMIT = 18500  # Includes the second multiple of the first marked prime.


def fits(a, b, p, r):
    return (max(abs(a), abs(b)) <= r and r < p and 2*r*r < p
            and 2*(r**3 + r**4) < p)


@lru_cache(None)
def gate(r):
    """Enumerate signed pairs with a common bounded denominator, once per pair."""
    box = {(Fraction(u, d), Fraction(v, d)) for d in range(1, r+1)
           for u in range(-r, r+1) for v in range(-r, r+1)}
    return {(x, y) for x, y in box if x.denominator % 2 == 0}


def code(x, y, p):
    return 1 + cells["residue"](x, p) + p*cells["residue"](y, p)


def read_grids(a, b):
    """Compute remaining hits directly. Check marked hits by rational evaluation."""
    h = reader["omitted"](a, b)
    assert h
    remaining, by_radius = {}, {}
    loss = [0]*(LIMIT+1)
    for p in range(2, LIMIT+1):
        if h % p == 0 or any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        r = max(abs(a), abs(b))
        if not fits(a, b, p, r):
            continue
        while fits(a, b, p, r+1):
            r += 1
        hits = cells["grid"](a, b, p)
        marks = cells["gate_codes"](2, r, p)
        if r not in by_radius:
            assert {code(x, y, p) for x, y in gate(r)} == marks
            by_radius[r] = {(x, y) for x, y in gate(r) if not reader["error"](a, b, x, y)}
        pairs = by_radius[r]
        assert len(marks) == len(gate(r))
        assert hits & marks == {code(x, y, p) for x, y in pairs}
        remaining[p] = len(hits - marks)
        loss[p] = len(pairs)
    return remaining, loss, by_radius


def check(a, b):
    remaining, loss, pairs = read_grids(a, b)
    if (a, b) == (-1, 1):
        both = {(Fraction(1, 4), Fraction(sign*7, 8)) for sign in (-1, 1)}
        assert not pairs[7] and pairs[8] == pairs[9] == both
        assert 23 not in remaining  # masked
    else:
        assert (a, b) == (2, -1) and not any(pairs.values())
        assert 5 not in remaining and 53 in remaining and 59 not in remaining
    # Compare the divisor pass with one contribution for every multiple.
    contributions = [0]*(LIMIT+1)
    for p in remaining:
        for n in range(p, LIMIT+1, p):
            contributions[n] += loss[p]
    assert divisor(loss) == contributions
    gap = totals(contributions)
    if (a, b) == (-1, 1):
        assert not any(gap[:9221]) and gap[9221] == contributions[18442] == 2
    else:
        assert not any(gap)
    row = [0] + [cells["uniform"]["value"](a, b, 0, n) for n in range(1, LIMIT+1)]
    print(f"A={a}, B={b}, eligible grids={len(remaining)}, marked grids={sum(map(bool, loss))}")
    # A fixed composite cofactor can have either sign or vanish.
    # Evaluate the larger indices separately by the inherited prime columns.
    value = cells["uniform"]["value"]
    for depth, prefix in enumerate(reader["layers"](a, b)):
        assert tuple(row[:len(prefix)]) == prefix
        cut = row.copy()
        for p, left in remaining.items():
            cut[p] = p + depth - left
        assert all(z == x + l for x, l, z in zip(row, loss, cut))
        if (a, b) == (-1, 1):
            p = 9221
            defects = []
            for k in (4, 25, 35, 49, 77):
                assert cut[k] == row[k]
                original = value(a, b, depth, p*k)
                assert original == row[p]*row[k]
                defect = cut[p]*cut[k] - original
                assert defect == loss[p]*row[k]
                assert bool(defect) == bool(row[k])
                defects.append(defect)
            assert defects[1]
            print(f"  i={depth}, p={p}, defects for k=4,25,35,49,77 are {defects}")
        row = divisor(row)
        full, rest = totals(row), totals(divisor(cut))
        assert all(rest[n] == full[n] + gap[n] for n in range(LIMIT+1))
        print(f"  i={depth}, full={full[-1]}, cut={rest[-1]}, gap={gap[-1]} at N={LIMIT}")
    assert depth == 4


if __name__ == "__main__":
    check(-1, 1)
    check(2, -1)
    print(f"Every endpoint from 0 to {LIMIT} checked at depths 0 to 4 for both equations.")
