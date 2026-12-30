"""Exact finite examples for the deletion test. No proof reads these results."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

scans = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
curve = scans["general"]
examples = {
    (0, 8): ((1, 3), (-2, 0), (F(-7, 4), F(13, 8))),
    (-7, 10): ((1, 2), (2, 2), (3, 4)),
    (-1, 0): ((-1, 0), (0, 0), (1, 0)),
    (-1, 1): ((0, 1), (1, 1), (3, 5)),
}


def reduce_pair(pair, p):
    return tuple(c.numerator * pow(c.denominator, -1, p) % p for c in pair)


def jump(total, p):
    return total[p] - 2*total[p-1] + total[p-2]


def check(show=False):
    counts = Counter()
    for (a, b), points in examples.items():
        assert all(curve["error"](a, b, *q) == 0 for q in points)
        totals = [scans["totals"](row) for row in scans["layers"](a, b)]
        assert all(jump(T, 2) == i for i, T in enumerate(totals))
        candidates = set(points) | {(x, -y) for x, y in points} | {(3, 4), (0, 2), (4, 2)}
        for p in curve["PRIMES"]:
            if not curve["omitted"](a, b) % p:
                continue
            N = curve["count"](a, b, p)
            for s in range(len(points)+1):
                old = points[:s]
                cells = {reduce_pair(q, p) for q in old}
                if len(cells) != s:
                    counts["old collisions"] += 1
                    continue
                for pair in sorted(candidates):
                    cell = reduce_pair(pair, p)
                    true_point = not curve["error"](a, b, *pair)
                    hit = not curve["error"](a, b, *cell) % p
                    fresh = pair not in old
                    new = hit and cell not in cells
                    rest = N - len(cells | ({cell} if hit else set()))
                    for i, T in enumerate(totals):
                        offset = rest + jump(T, p) - p
                        assert offset == i - s + (not new)
                        counts["offsets"] += 1
                        if not true_point and hit:
                            counts["accidental hits"] += 1
                        elif true_point and fresh and cell in cells:
                            counts["new collisions"] += 1
                        else:
                            assert (offset == i - s) == (true_point and fresh)
                            counts["separated"] += 1
                        if (show and (a, b) == (0, 8) and s == 0 and i == 1
                                and p in (11, 19, 367) and pair in (points[1], points[2], (3, 4))):
                            print(f"p={p:3} pair=({pair[0]},{pair[1]}) remaining={rest} "
                                  f"jump={jump(T, p)} offset={offset} point={true_point}")
    assert counts["accidental hits"] and counts["new collisions"] and counts["old collisions"]
    return counts


if __name__ == "__main__":
    print(dict(check(True)))
