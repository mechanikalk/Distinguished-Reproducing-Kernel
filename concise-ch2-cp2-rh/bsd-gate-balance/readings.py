"""Finite integer checks of BGbCheck at individual endpoints. No input to Lean.

A passing endpoint need not persist. These scans establish neither the tail
quantifiers in BGbAt and BGbTail nor fading or independence at any depth.
"""

from itertools import islice
from pathlib import Path
from runpy import run_path


root = Path(__file__).resolve().parents[1]
cells = run_path(str(root / "bsd-cell-return/readings.py"))
rows = run_path(str(root / "bsd-grid-rate/readings.py"))
reader = cells["reader"]
divisor, totals = rows["divisor"], rows["totals"]


def layers(a, b, limit):
    """Extend the actual coefficient row far enough to include the wide primes."""
    row = [0] + [cells["uniform"]["value"](a, b, 0, n) for n in range(1, limit+1)]
    for reference in reader["layers"](a, b):
        assert tuple(row[:len(reference)]) == reference
        yield row
        row = divisor(row)


def accepted(x, t, v, y, d):
    """Inclusive interval of all nonnegative k with 8 |(d+k) y x + v t| ≤ t."""
    assert t > 0 and v > 0 and y > 0 and d > 0
    if x >= 0:
        return 0, -1
    step = -8*y*x
    low = ((8*v-1)*t + step-1)//step - d
    high = (8*v+1)*t//step - d
    return max(0, low), high


def check(a, b, radius, pole, p, layers):
    hits = cells["grid"](a, b, p)
    marks = cells["gate_codes"](pole, radius, p)
    true = len(hits & marks)
    d = len(hits - marks) + 1  # Include infinity once.
    N = reader["count"](a, b, p)
    assert d + true == N and reader["omitted"](a, b) % p
    limit = len(layers[0])-1
    powers = []
    power = 1
    while power <= limit:
        powers.append(power)
        power *= p

    correct = other = endpoints = 0
    for i, (row, following) in enumerate(zip(layers, layers[1:])):
        y, v = (p-1)**i, p**(i+1)
        assert N == p+1+i-row[p] and N*y <= 3*v
        outside = row.copy()
        for power in powers:
            outside[power] = 0
        complement = totals(divisor(outside))
        full = totals(following)
        for n in range(1, limit+1):
            x, t = complement[n], n*(n+1)//2
            # Each retained power w contributes at w, 2w, ..., floor(n/w)w.
            inside = 0
            for w in powers:
                if w > n:
                    break
                h = n//w
                inside += row[w] * (h*(n+1) - w*h*(h+1)//2)
            assert inside + x == full[n]
            assert N*y*x + v*t == N*y*full[n] - (N*y*inside - v*t)

            low, high = accepted(x, t, v, y, d)
            for k in {true, true+1, max(0, true-1), low, max(0, low-1), max(0, high), max(0, high+1)}:
                assert (low <= k <= high) == (8*abs((d+k)*y*x + v*t) <= t)
            if low <= true <= high:
                assert low == high == true  # All other candidates excluded here.
                correct += 1
            elif low <= high:
                other += 1
            endpoints += 1
            if (a, b, radius, p, i) == (-1, 1, 1, 5, 0) and n in (30, 1000):
                assert low == high == (1 if n == 30 else 0)
                print(f"  p=5, depth 1, endpoint {n}, complement {x}, "
                      f"triangle {t}, accepted k={low}, actual k={true}")
    return true, endpoints, correct, other


def same_curve():
    """Keep both scan outputs when deleting either of two different points."""
    earlier = run_path(str(root / "bsd-long/selection/example.py"))
    # The original small illustration and the first retained prime wide
    # enough for the common denominator 8 and numerators -14 and 13.
    for p in (5, next(cells["retained"](0, 8, 14))):
        hits = cells["grid"](0, 8, p)
        readings = []
        for x, y in earlier["points"][:2]:
            assert reader["error"](0, 8, x, y) == 0
            pos = 1 + cells["residue"](x, p) + p*cells["residue"](y, p)
            assert pos in hits
            rest = hits - {pos}
            readings.append((len(rest), sum(rest)))
        (r, rs), (a, s) = readings
        assert r == a and rs != s and r + 2 == len(hits) + 1
        print(f"y^2=x^3+8, p={p}. Removing (-2,0) or (-7/4,13/8) leaves "
              f"{r} affine hits, sums {rs} and {s}. Both recover N={r+2}.")


def main():
    same_curve()
    endpoints = correct = other = 0
    for a, b in reader["SAMPLES"]:
        wide_sample = (a, b) == (-1, 1)
        data = list(layers(a, b, 10000 if wide_sample else reader["LIMIT"]))
        for r in ((1, 2, 8) if wide_sample else (max(abs(a), abs(b)),)):
            primes = tuple(islice(cells["retained"](a, b, r), 3))
            assert max(primes) < len(data[0])
            tallies = set()
            for p in primes:
                k, count, yes, wrong = check(a, b, r, 2, p, data)
                tallies.add(k)
                endpoints += count
                correct += yes
                other += wrong
            assert len(tallies) == 1
            if r == 8:
                assert tallies == {2}
            print(f"A={a}, B={b}, radius {r}, pole 2, primes {primes}, "
                  f"marked hits {tallies.pop()}, endpoints 1 to {len(data[0])-1}")
    assert correct and other
    print(f"{endpoints} prefix checks at depths 1 to 4. Actual count alone passed "
          f"{correct}, other counts alone passed {other}, none passed {endpoints-correct-other}.")
    print("Individual endpoints only. No tail, fading or independence conclusion.")


if __name__ == "__main__":
    main()
