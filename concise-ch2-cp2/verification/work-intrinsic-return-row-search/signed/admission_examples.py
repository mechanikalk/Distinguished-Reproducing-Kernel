"""Exact finite tests for before/after comparisons and the cut obstruction."""
from fractions import Fraction
from itertools import product

def units(table):
    return {row[0] for row in table if all(value == row[0] for value in row)}

def contacts(table):
    n = len(table)
    constant = {i for i, row in enumerate(table) if len(set(row)) == 1}
    return {(i, j) for i, j in product(range(n), repeat=2)
            if table[i][j] in constant or table[j][i] in constant}

def aligned(edges, n, a, b):
    def row(i):
        return {j for j in range(n) if (i, j) in edges}
    return row(a) == row(b) or not (row(a) & row(b))

def comparisons():
    # A one-entry change can retain incidence and the entire constant row.
    # These are raw tables. Neither is presented as a recovered plane.
    before = ((1, 1, 1), (1, 0, 1), (1, 2, 0))
    after = ((1, 1, 1), (1, 0, 2), (1, 2, 0))
    assert contacts(before) == contacts(after) == {(1, 1), (2, 2)}
    assert units(before) == units(after) == {1}
    assert before[0] == after[0] and before != after
    # A different unit can also appear without any change in contacts.
    other = ((2, 2, 2), (1, 0, 1), (1, 2, 0))
    assert contacts(before) == contacts(other) and units(other) == {2}
    # Exhaust the two-name, single-valued tables and test the extra image of the blank
    # in each qualifying case with the columns fixed. Repeated images are permitted.
    count = 0
    for a, b, c, d in product(range(2), repeat=4):
        table = ((a, b), (c, d))
        edges = contacts(table)
        for origin, unit in product(range(2), repeat=2):
            if table[origin] != (unit, unit) or any(i == origin for i, _ in edges):
                continue
            assert all(aligned(edges, 2, unit, i) for i in range(2))
            change = {(0, 0), (1, 1), (origin, unit)}
            assert all(aligned(edges, 2, k, x) == aligned(edges, 2, k, u)
                       for x, u in change for k in range(2))
            assert all((u, j) in edges for x, u in change for i, j in edges if i == x)
            assert any(table[origin][j] != table[unit][j] for j in range(2))
            count += 1
    assert count > 0
    print(count, "two-name cases retain directions and positive contacts but change a reading")

def cuts():
    # Use basis vectors and their partial sums in either sign convention.
    # Test each strict deletion and positive survivor, including the blank cut.
    count = 0
    for dimension in range(1, 9):
        for sign in (1, -1):
            length = min(dimension, 3)
            rows = [tuple(int(i == j) for i in range(dimension)) for j in range(length)]
            blank = (0,) * dimension
            points = [tuple(sign * int(i < j) for i in range(dimension))
                      for j in range(length + 1)]
            live = set(points)
            for r, row in enumerate(rows + [blank]):
                old = live
                live = {p for p in live if sum(a*b for a, b in zip(p, row)) == sign}
                assert points[r] in old - live and live == set(points[r+1:])
                count += 1
            assert not live
    print(count, "strict cut steps checked on coordinate witnesses for both signs")

def finite_growth():
    # A finite record can include negative, zero, and very large labels.
    values = [Fraction(v, 2) for v in range(-4, 6)]
    values.extend([Fraction(8), Fraction(729), Fraction(730**3)])
    count = 0
    for flags in product((False, True), repeat=len(values)-1):
        old = {Fraction(1)} | {v for v, take in zip((x for x in values if x != 1), flags) if take}
        top = max(old)
        y = (1 + top)**3
        assert y > top and y not in old
        assert old < old | {(1 + x)**3 for x in old}
        count += 1
    print(count, "finite rational records gain a new reading at the same unit")

if __name__ == "__main__":
    comparisons()
    cuts()
    finite_growth()
