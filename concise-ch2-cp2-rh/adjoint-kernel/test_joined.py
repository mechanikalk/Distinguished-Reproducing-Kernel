"""Exact external checks of the two ordered readings and reflected rows."""
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "joint-reflection"))
from test_joint import star, mul, norm, plus, neg, inv, cells, zero, one


def sub(x, y):
    return plus(x, neg(y))


def combined(x, y):
    k, l = cells(mul(x, star(y)))
    return plus(k, inv(l))


def distance(x, y):
    return sub(plus(combined(x, x), combined(y, y)), plus(combined(x, y), combined(y, x)))


def check_pair(x, y):
    xy, yx = cells(mul(x, star(y))), cells(mul(y, star(x)))
    assert tuple(map(star, xy)) == yx
    assert star(combined(x, y)) == combined(y, x)
    diff = sub(mul(x, x), mul(y, y))
    assert distance(x, y) == (6 * norm(diff), 0)


def check_reflection(x, probes):
    y = sub(one, star(x))
    h, j = sub(x, y), sub(x, star(x))
    assert star(h) == h and star(j) == neg(j)
    assert plus(x, y) == plus(one, j)
    assert norm(plus(one, j)) == 1 + norm(j)
    delta = distance(x, y)
    assert delta == (6 * norm(h) * (1 + norm(j)), 0)
    # The finite test includes the unit. Lean quantifies over every point.
    rows = all(combined(x, p) == combined(y, p) for p in probes)
    assert (delta == zero) == rows == (x[0] == F(1, 2))


if __name__ == "__main__":
    i = F(0), F(1)
    probes = (zero, one, neg(one), i, plus(one, i))
    assert cells(one)[1] == zero and combined(one, one) == (8, 0)
    assert combined(one, plus(one, i)) == (2, -12)
    assert combined(plus(one, i), one) == (2, 12)
    assert distance(one, neg(one)) == zero
    assert all(combined(one, p) == combined(neg(one), p) for p in probes)
    assert distance(zero, one) == (6, 0)
    assert distance((F(3, 4), F(4)), (F(1, 4), F(4))) == (F(195, 2), 0)
    grid = [(F(a, 4), F(b, 2)) for a in range(-4, 9) for b in range(-8, 9)]
    for x in grid:
        check_reflection(x, probes)
        for y in probes:
            check_pair(x, y)
    print(f"Checked {len(grid) * len(probes)} pairs and {len(grid)} reflections using exact rational coordinates.")
