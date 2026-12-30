"""Exact examples of abscissa recovery. No numbers here enter Lean."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path

rows = run_path(str(Path(__file__).resolve().parents[1] / "bsd-intersections/readings.py"))
CURVE = 0, 8
P, U, V = (F(2), F(4)), (F(1), F(3)), (F(-7, 4), F(-13, 8))
OTHER = -14, 29
SWAP_P, SWAP_U = (F(2), F(3)), (F(1), F(4))


def outputs(curve, left, right):
    a, b = curve
    (x, y), (u, v) = left, right
    if any(t**2 != s**3 + a*s + b for s, t in (left, right)):
        raise ValueError("off curve")
    if x == u:
        raise ValueError("same input abscissa")
    answers = []
    for sign in (1, -1):
        m = (v - sign*y) / (u - x)
        z = m*m - x - u
        t = sign*y + m*(z-x)
        assert t*t == z**3 + a*z + b
        answers.append(z)
    return tuple(answers)


def linear(x, u, pair):
    """Read A(x+u)+2B. No ordinates or coefficients as inputs."""
    z, t = pair
    if x == u or z == t:
        raise ValueError("distinct rows required")
    return (2*(x+u)+z+t)*(u-x)**2 / F(2) - x**3 - u**3


def recover(x, u, v, left, right):
    if u == v:
        raise ValueError("need different sums")
    l, r = linear(x, u, left), linear(x, v, right)
    a = (l-r)/(u-v)
    return a, (l-a*(x+u))/2


def exercise():
    x, u, v = P[0], U[0], V[0]
    left, right = outputs(CURVE, P, U), outputs(CURVE, P, V)
    assert outputs(OTHER, SWAP_P, SWAP_U) == left
    assert recover(x, u, v, left, right) == CURVE
    assert recover(x, u, v, left[::-1], right[::-1]) == CURVE
    for a, pair in ((u, left), (v, right)):
        print("inputs", x, a, "outputs", *pair, "linear value", linear(x, a, pair))
    print("Both equations give the first pair", CURVE, OTHER)
    print("Together the four triples give", *recover(x, u, v, left, right))
    for curve in (CURVE, OTHER):
        for i, row in enumerate(rows["layers"](*curve)[:4]):
            t = rows["totals"](row)
            assert t[2] == 2 + i
            print("curve", curve, "depth", i, "totals at 2, 11, 100", t[2], t[11], t[100])


if __name__ == "__main__":
    exercise()
