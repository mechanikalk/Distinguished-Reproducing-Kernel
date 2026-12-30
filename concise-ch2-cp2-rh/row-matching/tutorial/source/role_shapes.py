"""Forget labels after growth, or require old exchanges to survive each step.

The small experiment holds B and C fixed as the other names advance together.
Only the A,D,E,... block is tested for reciprocity. A change of names in the
finished table permutes both slots by one permutation, including B and C.
No birth order or unit is marked when comparing finished tables.
"""

from itertools import permutations, product

from repeating_roles import SEED, family, reproduces


def table(gaps):
    """Each entry of gaps specifies the two directed answers at one distance."""
    n = 3 + len(gaps)
    q = [list(row) for row in family("00", n)]
    copies = [0, *range(3, n)]
    for i, a in enumerate(copies):
        for gap, b in enumerate(copies[i+1:]):
            q[a][b], q[b][a] = gaps[gap]
    return tuple("".join(row) for row in q)


def relabel(q, p):
    return tuple("".join(q[i][j] for j in p) for i in p)


def check():
    assert table(()) == SEED
    print("total names | all labelled | all shapes | first 00 labelled | first 00 shapes | first 00 reciprocal shapes")
    for n in range(4, 8):
        changes = list(permutations(range(n)))
        shapes = {}
        for gaps in product(("00", "01", "10", "11"), repeat=n-3):
            q = table(gaps)
            old = table(gaps[:-1])
            assert reproduces(old, q, range(n-1))
            assert reproduces(old, q, [3, 1, 2, *range(4, n)])
            shapes[gaps] = min(relabel(q, p) for p in changes)
        fixed = {g: t for g, t in shapes.items() if g[0] == "00"}
        reciprocal = {t for g, t in fixed.items() if set(g) <= {"00", "11"}}
        print(n, len(shapes), len(set(shapes.values())), len(fixed),
              len(set(fixed.values())), len(reciprocal), sep=" | ")

    # Fix the old A,D exchange. An extension by just E must fix E too
    # if it is required to preserve this symmetry over the original names.
    swap = (3, 1, 2, 0, 4)
    for first in ("00", "11"):
        accepted = []
        for second in ("00", "01", "10", "11"):
            q = table((first, second))
            if relabel(q, swap) == q:
                accepted.append(second)
        assert accepted == [first]
        print("first pair", first, "second pair preserving exchange", accepted)


if __name__ == "__main__":
    check()
