"""Exact real-slice data for the incidence, pairing and cubic figures."""

from fractions import Fraction as F
from itertools import combinations, product


# Dictionary insertion order fixes the layout of every view of the example.
ROWS = {
    "P": (F(2), F(3)),
    "A": (F(2), F(0)),
    "D": (F(3), F(3)),
    "B": (F(3), F(0)),
    "S": (F(5), F(0)),
}
COLS = {
    "u": (F(-1, 2), F(0)),
    "v": (F(0), F(-1, 3)),
    "w": (F(-1, 5), F(-1, 5)),
    "t": (F(-1, 3), F(0)),
    "e": (F(1), F(0)),
}


def pairing(x, y):
    return x[0] * y[0] + x[1] * y[1]


def turn(x):
    return x[1], -x[0]


def project(x):
    return x[0] / (1 + x[0]), x[1] / (1 + x[0])


def double_area(a, b, c):
    return ((b[0] - a[0]) * (c[1] - a[1])
            - (b[1] - a[1]) * (c[0] - a[0]))


PAIRING = [[pairing(x, y) for y in COLS.values()] for x in ROWS.values()]
YES = [[h == -1 for h in row] for row in PAIRING]
CUBIC = [[(1 + h) ** 3 for h in row] for row in PAIRING]
EDGES = frozenset((name, col) for name, row in zip(ROWS, YES)
                  for col, yes in zip(COLS, row) if yes)
REBUILT = [[value == 0 for value in row] for row in CUBIC]
BITS = [[int(yes) for yes in row] for row in YES]


def four_cycles(edges):
    """Each bipartite four-cycle uses two rows and two columns."""
    return {(rows, cols) for rows in combinations(ROWS, 2)
            for cols in combinations(COLS, 2)
            if all(edge in edges for edge in product(rows, cols))}


def check():
    assert list(ROWS) == ["P", "A", "D", "B", "S"]
    assert list(COLS) == ["u", "v", "w", "t", "e"]
    hits = {name: {col for col, yes in zip(COLS, row) if yes}
            for name, row in zip(ROWS, YES)}
    assert hits == {"P": {"u", "v", "w"}, "A": {"u"}, "D": {"v", "t"},
                    "B": {"t"}, "S": {"w"}}
    assert all(len(a & b) <= 1 for a, b in combinations(hits.values(), 2))
    assert len(EDGES) == 8 and not four_cycles(EDGES)
    corners = set(product(("P", "A"), ("u", "w")))
    assert EDGES & corners == {("A", "u"), ("P", "u"), ("P", "w")}
    assert four_cycles(EDGES | {("A", "w")}) == {(("P", "A"), ("u", "w"))}
    for i, x in enumerate(ROWS.values()):
        assert turn(turn(x)) == (-x[0], -x[1])
        assert turn(turn(turn(turn(x)))) == x
        for j, y in enumerate(COLS.values()):
            h = pairing(turn(x), turn(y))
            assert h == PAIRING[i][j]
            assert (1 + h) ** 3 == CUBIC[i][j]
            assert (CUBIC[i][j] == 0) == REBUILT[i][j] == YES[i][j]
            assert BITS[i][j] == int(REBUILT[i][j])

    # The bit records incidence, not the numerical value of the compact kernel.
    assert BITS[0][3:] == [0, 0] and PAIRING[0][3:] == [F(-2, 3), F(2)]
    assert (YES[0][4], BITS[0][4], CUBIC[0][4]) == (False, 0, 27)  # P,e
    assert (YES[0][0], BITS[0][0], CUBIC[0][0]) == (True, 1, 0)    # P,u
    for x, y in product((0, 1), repeat=2):
        outputs = [z for z in (0, 1) if x * y + z == 1]
        assert outputs == [int(not (x and y))]

    # The negative value here is on the full algebraic chart, outside the ball.
    h = pairing(ROWS["P"], COLS["e"])
    assert h == 2 and CUBIC[0][4] == 27 and (1 - h) ** -3 == -1

    # Compute both determinants directly from vertices, independently of K.
    t = h
    p = -2 - t
    assert p == -4
    triangle = ((t, F(0)), (p, F(0)), (p, F(1)))
    d = double_area(*triangle)
    projected = double_area(*(project(x) for x in triangle))
    assert d == -6 and projected == F(-2, 9)
    assert d / projected == CUBIC[0][4] == 27


if __name__ == "__main__":
    check()
    print("Verified all 25 comparisons, graph recovery, NAND, the quarter turn "
          "and the area ratio 27.")
