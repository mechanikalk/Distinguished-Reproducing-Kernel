"""Two different cells can give the same signed totals. Finite checks only."""
from fractions import Fraction
from pathlib import Path
from runpy import run_path

readings = run_path(str(Path(__file__).with_name("readings.py")))
rows, spacing = readings["rows"], readings["spacing"]
R = 10


def check(k):
    a = k*(4*k+1)
    x, y = Fraction(1, 4), Fraction(8*k+1, 8)
    assert y*y == x**3 + a*x
    mask = rows["general"]["omitted"](a, 0)
    f, h = rows["layers"](a, 0)[:2]
    counts = {}
    for p in rows["PRIMES"]:
        if p > R*R:
            break
        if mask % p == 0:
            assert p <= R  # Every prime in the outer sum is retained here.
            continue
        hit = {(u, v) for u in range(p) for v in range(p)
               if (u**3 + a*u - v*v) % p == 0}
        cell = tuple(q.numerator * pow(q.denominator, -1, p) % p for q in (x, y))
        assert (0, 0) in hit and cell in hit and cell != (0, 0)
        counts[p] = len(hit), len(hit - {(0, 0)}), len(hit - {cell})
        assert counts[p] == (p-f[p], p-h[p], p-h[p])
        labels = {1+u+p*v for u, v in hit}
        other = 1+cell[0]+p*cell[1]
        origin_sum = sum(labels - {1})
        other_sum = sum(labels - {other})
        assert origin_sum + 1 == other_sum + other == sum(labels)
        assert origin_sum != other_sum
        if p == 11:
            print("A", a, "at 11, cells", (0, 0), cell, "counts", counts[p],
                  "index sums", sum(labels), origin_sum, other_sum)

    for n in range(R*R+1):
        weights = {p: spacing(h, n, p) for p in counts if R < p <= n}
        before, origin, other = (sum(counts[p][i]*w for p, w in weights.items())
                                 for i in range(3))
        change = readings["check"]((a, 0), 0, R, n)[2]
        assert origin == other == before - change
    print(len(counts), "retained grids,", R*R+1, "prefixes")
    print("At 100, before and after each deletion", before, origin, other, "change", change)


if __name__ == "__main__":
    for k in (1, 2, 6):
        check(k)
