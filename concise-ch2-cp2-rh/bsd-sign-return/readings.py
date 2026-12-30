"""Finite checks of the prime columns. No proof data enters Lean."""
from itertools import accumulate
from pathlib import Path
from runpy import run_path

reader = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
base = reader["general"]
CURVE = -4, 1


def columns(a, b, p, depth, through):
    if base["omitted"](a, b) % p == 0:
        raise ValueError("omitted prime")
    # Count all cells at p before reading any powers.
    v = 1 + p - base["count"](a, b, p)
    row = [1, v]
    while len(row) <= through:
        row.append(v * row[-1] - p * row[-2])
    layers = [row]
    for _ in range(depth):
        layers.append(list(accumulate(layers[-1])))
    return layers


def first(row):
    return next((i for i, x in enumerate(row) if x < 0), None)


def check():
    # Compare prime recurrence, full divisor sums and actual second differences.
    checked = shifted = jumps = 0
    for a, b in [CURVE, *base["SAMPLES"], (0, 8), (-7, 10)]:
        layers = reader["layers"](a, b)[:6]
        totals = [reader["totals"](row) for row in layers]
        for p in base["PRIMES"]:
            if base["omitted"](a, b) % p == 0:
                continue
            cols = columns(a, b, p, 5, 64)
            for g, t, col in zip(layers, totals, cols):
                for k, x in enumerate(col[1:], 1):
                    n = p ** k
                    if n > base["LIMIT"]:
                        break
                    assert x == g[n] == t[n] - 2*t[n-1] + t[n-2]
                    jumps += 1
            j = first(cols[0])
            assert j is not None and j < 64  # Only for this finite sample.
            for E in range(6):
                ids = [first(col) for col in cols[:E+1]]
                if p <= 18*(E+1)**2:
                    continue
                assert all(k in (j, j+1) for k in ids)
                assert ids == sorted(ids)
                for i, col in enumerate(cols[:E+1]):
                    for m in range(1, len(col)):
                        if min(col[:m+1]) >= 0:
                            assert min(cols[0][:m]) >= 0
                            assert all(i*x <= y for x, y in zip(col[:m-1], col[1:m]))
                checked += 1
                shifted += j != ids[-1]
    return checked, shifted, jumps


def transfers():
    """Check the proposed weight inequality separately from the Lean result."""
    from fractions import Fraction

    def loss(x):
        return max(0, -x)

    seen = steps = 0
    for a, b in [CURVE, *base["SAMPLES"], (0, 8), (-7, 10)]:
        for i in range(1, 6):
            old = new = rest = Fraction(0)
            omitted = [1] + [0]*16
            for _ in range(i):
                omitted = list(accumulate(omitted))
            for p in base["PRIMES"]:
                if p <= 2*i or base["omitted"](a, b) % p == 0:
                    continue
                cols = columns(a, b, p, i, 16)
                v, prev, row = cols[0][1], cols[-2], cols[-1]
                assert -p <= v <= p
                for k in range(1, 16):
                    d = p**k
                    if d > base["LIMIT"]:
                        break
                    assert d*p <= base["LIMIT"]**2
                    r = omitted[k+1]
                    assert 0 <= r <= i**(k+1)
                    assert p*prev[k] == (p-v)*row[k] + row[k+1] - r
                    assert p*loss(prev[k]) <= 2*p*loss(row[k]) + loss(row[k+1]) + r
                    old += Fraction(loss(prev[k]), d)
                    new += Fraction(loss(row[k]), d)
                    rest += Fraction(r, p*d)
                    seen += 1
                # Only the first power beyond the cutoff can still be needed.
                new += Fraction(loss(row[k]), d)
            assert old <= 3*new + rest and rest <= i
            steps += 1
    return seen, steps


def example(p):
    cols = columns(*CURVE, p, 3, 8)
    return [first(col) for col in cols], [col[1:5] for col in cols]


if __name__ == "__main__":
    print("Curve", CURVE, "depths 0 through 3, sufficient bound p > 288")
    for p in (307, 5):
        ids, cols = example(p)
        print("prime", p, "first negative exponents", *ids)
        for i, row in enumerate(cols):
            print(" layer", i, "first four positive powers", *row)
    for i, g in enumerate(reader["layers"](*CURVE)[:4]):
        t = reader["totals"](g)
        print("layer", i, "totals at 305, 306, 307", *t[305:308],
              "second difference", t[307]-2*t[306]+t[305])
    print("Admissible finite comparisons, shifted first negatives, checked jumps", *check())
    print("Exploratory weight comparisons, layer sums", *transfers())
