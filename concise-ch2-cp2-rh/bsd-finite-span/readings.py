"""Small exact checks of the existing scans and bounded line rule. No input to Lean."""

from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path
from runpy import run_path


prior = run_path(str(Path(__file__).resolve().parents[1] / "bsd-square-return/readings.py"))
cells, reader = prior["cells"], prior["reader"]


def pairs(r):
    return {(Fraction(a, d), Fraction(b, d)) for d in range(1, r + 1)
            for a, b in product(range(-r, r + 1), repeat=2)}


def closure(seed, signs, box):
    reached = {x for x, _ in signs if x in seed}
    rules = set()
    for m, b in box:
        line = {x for x, y in signs if m*x + b == y}
        for x, y in product(line, repeat=2):
            z = m*m - x - y
            if z in line:
                rules.add((x, y, z))
    while True:
        step = {z for x, y, z in rules if x in reached and y in reached}
        if step <= reached:
            return reached
        reached.update(step)


def check():
    a, b = -1, 1
    layers = list(reader["layers"](a, b))
    stats = dict(faces=0, squares=0, false_singletons=0, queries=0)
    for r, primes in ((1, (5, 7, 11, 13)), (2, (53, 59)), (3, (223, 227))):
        box = pairs(r)
        actual = {pt for pt in box if reader["error"](a, b, *pt) == 0}
        assert len(actual) == 6
        for p in primes:
            assert 2*(r**3 + r**4) < p and reader["omitted"](a, b) % p
            index = {pt: 1 + cells["residue"](pt[0], p) + p*cells["residue"](pt[1], p)
                     for pt in box}
            assert len(set(index.values())) == len(box)
            hits = cells["grid"](a, b, p)
            rest = {pt: hits - {i} for pt, i in index.items()}
            changed = {pt for pt in box if sum(rest[pt]) != sum(hits)}
            assert changed == actual
            for i, row in enumerate(layers[:-1]):
                # The same two consecutive differences as in BGdJump.
                total = prior["totals"](row)
                jump = total[p] - 2*total[p-1] + total[p-2]
                assert jump == row[p]
                now = {pt for pt in box if len(rest[pt]) + jump + 1 == p + i}
                assert now == actual
                complement = list(row)
                power = 1
                while power < len(row):
                    complement[power] = 0
                    power *= p
                y = prior["totals"](prior["divisor"](complement))
                q, v = (p-1)**i, p**(i+1)
                for x in range(1, isqrt(len(row)-1) + 1):
                    n = x*x
                    u = n*(n+1)//2

                    def passes(count):
                        return 8*abs(count*q*y[n] + v*u) <= u

                    face = passes(len(hits) + 1)
                    raw = {pt for pt in box if passes(len(rest[pt]) + 2)}
                    marked = raw & changed
                    stats["squares"] += 1
                    stats["faces"] += int(face)
                    stats["false_singletons"] += len(raw - changed)
                    assert marked == (actual if face else set())
                    if (r, p, i, n) == (1, 5, 0, 121):
                        assert (0, 0) in raw and not marked and not face
                    if (r, p, i, n) == (1, 5, 0, 36):
                        assert face and closure({1}, marked, box) == {-1, 0, 1}
                        assert closure({-1}, marked, box) == {-1}
                        assert closure({0, 1}, marked, box) == {-1, 0, 1}
                    for seed in ({1}, {-1}, {0}, {-1, 0}, {0, 1}, {-1, 1}):
                        later = closure(seed, marked, box) if marked else set()
                        assert later == (closure(seed, now, box) if face else set())
                        stats["queries"] += 1
    return stats


if __name__ == "__main__":
    print(check())
