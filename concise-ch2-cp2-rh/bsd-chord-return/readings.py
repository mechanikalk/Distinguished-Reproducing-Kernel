"""Finite examples on the same signed rows. No sample certifies freedom or fading."""
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parent.parent
cube = run_path(str(ROOT / "bsd-cube/readings.py"))
affine = run_path(str(ROOT / "bsd-affine/readings.py"))
curve = affine["curve"]
MODEL = (-7, 10)
CHOICES = ((-3, 2), (-2, 4), (-1, 4))
RETURN = cube["TRIPLE"]


def tangent(a, point):
    x, y = point
    m = cube["F"](3*x*x+a, 2*y)
    z = m*m - 2*x
    return z, y+m*(z-x)


def old_position(a, point):
    """Two applications of the line rule to an existing position."""
    return cube["chord"](point, tangent(a, point))


def stages(choices):
    """Keep repetitions. A dependent choice can give a collision."""
    marks = ()
    yield marks
    for x, b in choices:
        new = []
        for point in ((x, b), (x, -b)):
            new.append(point)
            new.extend(cube["chord"](point, old) for old in marks)
        marks += tuple(new)
        yield marks


def at_prime(a, b, choices, p):
    if curve["omitted"](a, b) % p == 0:
        raise ValueError("Omitted prime")
    full = cube["cells"](a, b, p)
    row = curve["coefficients"](a, b)[:p+1]
    result = []
    for depth, marks in enumerate(stages(choices)):
        if depth:
            row = affine["divisors"](row)
        marked = {cube["reduce_pair"](point, p) for point in marks}
        if len(marked) != len(marks) or not marked <= full:
            raise ValueError("Lost or repeated marks")
        weight = affine["weights"](row)
        totals = affine["total"](row)
        rest = sum(weight[d]*affine["spaced"](totals, d, p) for d in range(2, p))
        result.append((depth, len(marks), len(full-marked), row[p], totals[p], rest))
    return result


if __name__ == "__main__":
    for p in curve["PRIMES"][:30]:
        try:
            table = at_prime(*MODEL, CHOICES, p)
        except ValueError:
            continue
        print("prime", p, "projective count", curve["count"](*MODEL, p))
        print("depth  marks  remaining  coefficient  total  rest  total+rest")
        for row in table:
            print(*row, sum(row[-2:]))
        break
    else:
        raise ValueError("No separating prime in the example range")
