"""Exact finite checks of the two signed scans. Nothing here enters Lean."""

from fractions import Fraction
from itertools import accumulate
from math import gcd, lcm
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
previous = run_path(str(ROOT / "bsd-prime-multiplicity/readings.py"))
reader, value, scan, divide = (previous[key] for key in ("reader", "value", "scan", "divide"))
CASES = (*reader["SAMPLES"], (25, 67))
DEPTHS = 5
MASKS = (1, 6, 35, 70, 175)
LIMIT = 320


def track(f):
    """Check each prefix, including the empty prefix at index zero."""
    assert f[0] == 0
    first, second = list(accumulate(f)), scan(f)
    h = v = w = e = mixed = 0
    for i, (x, p, a) in enumerate(zip(f, first, second)):
        prior = second[i-1] if i else 0
        assert a == prior+p
        mixed += prior*x
        e += p*p
        w += abs(p)
        v += abs(x)
        assert e == a*p-mixed
        assert abs(mixed) <= h*v
        h = max(h, abs(a))
        assert abs(p) <= v
        assert e <= a*p+h*v <= 2*h*v
        assert w*w <= i*e
    return p, a, v, w, e, h


def slice_row(g, scale):
    """BSpSlice uses a single positive common multiple for the entire scan."""
    assert scale > 0 and all(scale % i == 0 for i in range(1, len(g)))
    return [0] + [(scale//i)*g[i] for i in range(1, len(g))]


def check():
    scale = lcm(*range(1, LIMIT+1))
    checked = 0
    for a, b in CASES:
        assert reader["omitted"](a, b)
        row = list(reader["coefficients"](a, b)[:LIMIT+1])
        for depth in range(DEPTHS):
            assert all(row[i] == value(a, b, depth, i) for i in range(1, LIMIT+1))
            # First compute D^depth. Then keep exactly the indices coprime to t.
            for t in MASKS:
                g = [x if gcd(i, t) == 1 else 0 for i, x in enumerate(row)]
                f = slice_row(g, scale)
                result = track(f)
                assert track(slice_row(g, 2*scale)) == tuple(
                    x*(4 if j == 4 else 2) for j, x in enumerate(result))
                exact = [0] + [Fraction(x, i) for i, x in enumerate(g) if i]
                assert scan(f) == [scale*x for x in scan(exact)]
                checked += 2*len(g)
            row = divide(row)
    return checked


def examples():
    # The unweighted coefficient itself is also an integral signed test row.
    raw = reader["coefficients"](-1, 0)[:9]
    assert list(accumulate(raw))[1:] == [1]*4 + [-1]*4
    assert track(raw) == (-1, 0, 3, 8, 8, 4)
    print("Unweighted y^2=x^3-x, depth 0, n=8, P=(1,1,1,1,-1,-1,-1,-1)")
    print("  A=0, W=8, E=8, V=3, max|A|=4. Here W^2=n E.")

    # Generic signed input, separate from the short-equation checks.
    assert track(slice_row([0, 1, -4], 2)) == (-2, 0, 6, 4, 8, 2)
    print("Signed slice example G=(1,-4), scale 2, n=2, F=(2,-4), A=0, W=4, E=8.")

    g = reader["coefficients"](25, 67)[:49]
    scale = lcm(*range(1, 49))
    _, a, _, w, _, _ = track(slice_row(g, scale))
    assert 0 < 7_000_000*abs(a) < w and w > 20*scale
    print("Divided y^2=x^3+25x+67, depth 0, no further omissions, n=48")
    print(f"  A/scale={Fraction(a, scale)}, W/scale={Fraction(w, scale)}")
    print("  0 < 7000000 |A| < W. This endpoint has cancellation without exact vanishing.")


def cube_check():
    """Compare two single-cell deletions. Finite grid agreement makes no span claim."""
    shallow = run_path(str(ROOT / "bsd-shallow/readings.py"))
    x, y = Fraction(-7, 4), Fraction(13, 8)
    slope = 3*x*x/(2*y)
    u = slope*slope-2*x
    v = slope*(x-u)-y
    points = ((x, y), (u, v))
    assert x != u and all(reader["error"](0, 8, *point) == 0 for point in points)
    # The second point has a denominator divisible by 13.
    primes = (5, 7, 11, 17, 19, 37, 367)
    row = reader["coefficients"](0, 8)[:max(primes)+1]
    totals = []
    for depth in range(4):
        table = scan(row)
        assert table[2]-2 == depth
        totals.append(table)
        row = divide(row)
    print(f"y^2=x^3+8, P=({x},{y}), 2P=({u},{v}). Single-cell deletions at depths 0 to 3.")
    for p in primes:
        assert p in reader["PRIMES"] and reader["omitted"](0, 8) % p
        grid = {(a, b) for a in range(p) for b in range(p)
                if reader["error"](0, 8, a, b) % p == 0}
        cells = [shallow["reduce_pair"](point, p) for point in points]
        assert len(set(cells)) == 2 and set(cells) <= grid
        # CountRead in BEnMatch uses the affine count c. BVTally includes infinity.
        remaining = [len(grid-{cell}) for cell in cells]
        assert remaining[0] == remaining[1] == reader["count"](0, 8, p)-2
        jumps = []
        for table in totals:
            k, jump = table[2]-2, shallow["jump"](table, p)
            jumps.append(jump)
            matches = [c+2**k+jump == 1+p+k for c in remaining]
            assert matches == [k == 1, k == 1]
        if p in (11, 19, 367):
            print(f"  p={p}, cells={cells}, affine counts={remaining}, jumps={jumps}")
    return len(primes)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that the checks execute.")
    examples()
    print(f"Checked {cube_check()} retained primes. Both lists match exactly at depth 1. "
          "These finite comparisons do not decide span membership.")
    print(f"Checked {check()} scaled prefixes from 0 through {LIMIT} for {len(CASES)} equations, "
          f"depths 0 through {DEPTHS-1}, t in {MASKS} and two common multiples.")
