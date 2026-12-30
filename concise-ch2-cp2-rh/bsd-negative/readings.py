"""Finite arithmetic checks. The Lean proof reads no example data."""
from math import gcd
from pathlib import Path
from runpy import run_path

scan = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
totals = scan["totals"]
limit = scan["LIMIT"]


def row_loss(row):
    absolute = totals(tuple(map(abs, row)))
    signed = totals(row)
    return tuple(a-abs(t) for a, t in zip(absolute, signed))


def check(show=False):
    # Recheck both marks on the same p = 11 layer of y² = x³ + 8.
    # Each has c + G(p) = p with G(p) = 1. The numerical test holds for both.
    paired = run_path(str(Path(__file__).resolve().parents[1] / "bsd-depth-mass/readings.py"))
    paired["one_point_comparison"](show)
    p, i = 11, 1
    b = scan["layers"](0, 8)[i][p]
    assert b == 1 and i*i + b*b < p
    if show:
        print("Both one-point counts pass with i =", i, "and b =", b)
    losses = all_terms = rough = squares = shifts = first_steps = 0
    if show:
        print("Equation, depth, first negative index, first cancellation, loss at 1000")
    for A, B in scan["CURVES"]:
        layers = scan["layers"](A, B)
        h = scan["general"]["omitted"](A, B)
        f = layers[0]
        original = row_loss(f)
        whole = totals(tuple(map(abs, f)))
        for i, row in enumerate(layers):
            loss = row_loss(row)
            neg = next((n for n, x in enumerate(row) if x < 0), limit+1)
            for m in range(1, limit+1):
                assert (loss[m] > 0) == (m >= neg)
                assert (m-1)*loss[m] >= m*loss[m-1]
                losses += 1
            if show and i in (0, 1, 2, 3, 8):
                entry = (neg, loss[neg]) if neg <= limit else ("absent", 0)
                print(f"({A:2}, {B:2}) {i:2} {str(entry[0]):>6} {entry[1]:8} {loss[-1]:13}")
            for d in range(1, limit+1):
                if row[d] >= 0:
                    continue
                small = totals(tuple(abs(row[j]) if gcd(d, j) == 1 else 0
                                     for j in range(limit//d+1)))
                for n in range(1, len(small)):
                    assert loss[n*d] >= small[n]
                    rough += 1
        for p in scan["PRIMES"]:
            if h % p == 0 or p*p > limit:
                continue
            d = 1
            while p*p*d <= limit:
                s = p*p*d
                l, b = p*f[d], -f[p*d]
                for n in range(1, limit//s+1):
                    assert l*f[n] + b*f[p*n] + f[s*n] == 0
                    all_terms += 1
                    shifts += n % p == 0
                    if l > 0 and b >= 0:
                        assert whole[n] <= (l+b+1)*original[s*n]
                        first_steps += 1
                d *= p
            for i, row in enumerate(layers):
                c = p-f[p]-i
                if c < 0:
                    continue
                # Only the arithmetic after i distinct cell removals.
                # No claim is made that a list passes the span condition.
                b = max(p-c, 0)
                assert row[p] == p-c
                if b*b+i*i >= p:
                    continue
                for j in range(i+1):
                    assert min(layers[j][p], layers[j][p*p]) < 0
                    squares += 1
                if show and (A, B, p, i) == (-7, 10, 11, 3):
                    print("Remaining count", c, "and (G(p), G(p²)) at depths 0 to 3",
                          [(g[p], g[p*p]) for g in layers[:4]])
    result = (losses, rough, all_terms, shifts, first_steps, squares)
    if show:
        print("Cuts, coprime bounds, recurrence checks, including multiples of p,",
              "full loss bounds, grid tests")
        print(*result)
    return result


if __name__ == "__main__":
    check(True)
