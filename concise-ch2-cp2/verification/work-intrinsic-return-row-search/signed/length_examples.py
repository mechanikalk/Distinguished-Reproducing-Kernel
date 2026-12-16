"""Finite exact checks. Reconstruct outputs from diagonal lengths and cut depth."""
from fractions import Fraction
from itertools import product

from examples import E, I, O, add, check, diagonal, mul, neg, norm, scale, star, wedge
from center_examples import pairing, reading
from converse_examples import MASK, dual, read_group, reverse_by_label, sample


def attainable(points, target):
    # Distinct names can have equal rows. Keep names as indices throughout.
    rows = [frozenset(k for k, y in enumerate(points) if pairing(x, y) == target)
            for x in points]
    return surviving(rows)


def surviving(rows):
    current, sizes = {frozenset(range(len(rows)))}, []
    while current:
        sizes.append(len(current))
        current = {r & s for r in rows for s in current if not s <= r}
    return sizes


def contrast(a, b):
    total = tuple(add(x, y) for x, y in zip(a, b))
    return diagonal(total, 1) - diagonal(a, 1) - diagonal(b, 1)


def run(t, n, depth):
    u, v = 2, t
    for _ in range(depth):
        u, v = v, t*v - n*u
    return u


def from_lengths(a, b, turn, depth):
    # Only diagonal evaluations. The normalized measurement is never an input.
    t, s = contrast(a, b), contrast(scale(turn, a), b)
    n = Fraction(t*t + s*s, 4)
    u, v = run(t, n, depth), run(s, n, depth)
    # tr(z)=u and tr(-turn*z)=v, without division by n.
    return (Fraction(u, 2), turn[1]*Fraction(v, 2)), n


def mixed(z):
    # This alteration commutes with each turn and with extended reciprocal.
    return neg(z) if z[0] and z[1] else z


def projected_input(points, cells):
    """Recover constant rows, unit names and undirected incidence as finite sets."""
    marks = [(points[i], z) for i, row in enumerate(cells)
             for z in frozenset.intersection(*row)]
    units = {z for _, z in marks}
    if len(units) != 1:
        return None
    unit = units.pop()
    blanks = {p[0] for p, _ in marks if p[1] == O}
    edges = [[bool(c & blanks) for c in row] for row in cells]
    links = [frozenset(j for j in range(len(points)) if edges[i][j] or edges[j][i])
             for i in range(len(points))]
    return points.index((unit, O)), links


def rebuild_checks(points, table, mate):
    # Supply the coordinate chart and inverse externally in this finite test.
    # No assumption about the sizes of individual candidate cells is used.
    ids = range(len(points))
    empty = frozenset()
    def singleton(z):
        return frozenset((z,))

    def output(cells):
        data = projected_input(points, cells)
        if data is None:
            return None
        unit, links = data
        depth = len(surviving(links)) - 1
        compact = [[from_lengths((E,) + x, (E,) + y, I, depth)[0] for y in points]
                   for x in points]
        return dual(compact, read_group(compact)[2]) if unit in links[unit] else compact

    def wrap(arr):
        return [[singleton(z) for z in row] for row in arr]

    check(output([[empty for _ in ids] for _ in ids]) is None, 'empty predicate')
    count = 0
    for baseline in (table, mate):
        given = wrap(baseline)
        corrupt = [[empty if z not in (O, E) else singleton(z) for z in row] for row in baseline]
        # Deliberately make some cells multivalued and leave others empty.
        for i, j in product(ids, repeat=2):
            if baseline[i][j] not in (O, E) and (i+j) % 3 == 0:
                corrupt[i][j] = frozenset((I, neg(I)))
        check(any(not c for row in corrupt for c in row) and
              any(len(c) == 2 for row in corrupt for c in row), 'degenerate corruption')
        for cells in (given, wrap(reverse_by_label(baseline, MASK)),
                      wrap([[mixed(z) for z in row] for row in baseline]), corrupt):
            check(projected_input(points, cells) == projected_input(points, given),
                  'changed contacts or unit')
            check(output(cells) == baseline, 'failed recovery')
            count += 1
        # A second constant unit violates coherence.
        split = wrap(baseline)
        split[points.index((O, O))] = [frozenset((E, I)) for _ in ids]
        check(output(split) is None, 'incompatible constant rows')
    print(count, 'rebuilds passed, including missing and multivalued cells on both faces')


def trials():
    points = sample()
    cuts = [attainable(points, target) for target in (neg(E), E)]
    depth = len(cuts[0]) - 1
    check(depth == 3 and cuts[0] == cuts[1], 'strict cuts', cuts)
    check(attainable(points + points[::4], neg(E)) == cuts[0], 'duplicated names')
    check(len(attainable([(O, O), (E, O), (neg(E), O)], neg(E))) == 3, 'line depth')
    print('Distinct surviving sets by depth for both contacts:', cuts[0])
    table = []
    wrong_depth = zeros = 0
    for x in points:
        row = []
        for y in points:
            a, b = (E,) + x, (E,) + y
            z, n = from_lengths(a, b, I, depth)
            check((z, n) == from_lengths(a, b, neg(I), depth), 'opposite turn', x, y)
            check(z == reading(x, y, True), 'compact mismatch', x, y, z)
            check(n == norm(add(E, pairing(x, y))), 'norm', x, y)
            den = diagonal(a, 1)*diagonal(b, 1)
            check(den - n == diagonal(wedge(a, b), 1), 'quadrance', x, y)
            wrong_depth += from_lengths(a, b, I, depth - 1)[0] != z
            zeros += z == O
            row.append(z)
        table.append(row)
    actions = read_group(table)
    mate = dual(table, actions[2])
    check(mate == [[reading(x, y, False) for y in points] for x in points], 'partner')
    check(read_group(mate) == actions and dual(mate, actions[2]) == table, 'return')
    rebuild_checks(points, table, mate)
    check(zeros and wrong_depth, 'degenerate sample')
    print(len(points)**2, 'cells per face,', zeros, 'compact zeros,', wrong_depth,
          'mismatches stopping one cut early')
    switched = reverse_by_label(table, MASK)
    other = [[mixed(z) for z in row] for row in table]
    other_mate = [[mixed(z) for z in row] for row in mate]
    check(read_group(other) == read_group(other_mate) == actions, 'changed group')
    check(dual(other, actions[2]) == other_mate and dual(other_mate, actions[2]) == other,
          'mixed return')
    n1 = n2 = 0
    for a, b in product(range(len(points)), repeat=2):
        z, r, s = table[a][b], switched[a][b], other[a][b]
        check(mixed(mul(neg(I), z)) == mul(neg(I), s), 'turn failure')
        check((s == O) == (z == O) and (a != b or s == z), 'contact or diagonal')
        check(r[0] == z[0], 'first trace detects a conjugation')
        if r != z:
            check(r[1] != z[1], 'missing second trace')
            n1 += 1
        if s != z:
            check(s != star(z) and s[0] != z[0], 'not an independent alteration')
            n2 += 1
    check(n1 and n2, 'missing alterations')
    print(n1, 'reversed entries detected by the second trace,', n2,
          'mixed entries detected despite passing the turn law')


if __name__ == '__main__':
    trials()
