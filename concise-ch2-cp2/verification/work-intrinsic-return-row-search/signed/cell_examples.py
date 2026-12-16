"""Exact finite probes for two cubic cells over Q(s), s² = -3."""
from collections import Counter
from fractions import Fraction
from itertools import product


O, E, S = (0, 0), (1, 0), (0, 1)


def check(ok, *data):
    if not ok:
        raise ValueError(data)


def star(a):
    return a[0], -a[1]


def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    return a[0]*b[0] - 3*a[1]*b[1], a[0]*b[1] + a[1]*b[0]


def cube(a):
    return mul(a, mul(a, a))


def inv0(a):
    if a == O:
        return O
    norm = a[0]**2 + 3*a[1]**2
    return Fraction(a[0], norm), Fraction(-a[1], norm)


def cells(a):
    return cube(add(E, a)), inv0(cube((1-a[0], -a[1])))


def scalar_checks():
    count = Counter()
    grid = tuple((Fraction(i, 2), Fraction(j, 2))
                 for i, j in product(range(-4, 5), range(-2, 3)))
    first = {a: cells(a) for a in grid}
    second = {a: cells(add(a, a)) for a in grid}
    check(first[S] == first[star(S)] == ((-8, 0), (Fraction(-1, 8), 0)), 'skew')
    check(second[S] != second[star(S)], 'double the skew probe')
    check(first[E][1] == O and first[(-1, 0)][0] == O, 'zero extension')
    for a, b in product(grid, repeat=2):
        hit = first[a] == first[b]
        trap = add(a, b) == O and mul(a, b) == (3, 0)
        check(hit == (a == b or trap), 'joint collision', a, b)
        check((hit and second[a] == second[b]) == (a == b), 'two probes', a, b)
        count['ordered scalar pairs'] += 1
        count['skew collisions'] += hit and a != b
        count['compact alone misleading'] += first[a][0] == first[b][0] and not hit
        count['partner alone misleading'] += first[a][1] == first[b][1] and not hit
    check(all(count.values()), 'scalar coverage')
    return count


def pair(x, y):
    return add(mul(x[0], star(y[0])), mul(x[1], star(y[1])))


def double(x):
    return add(x[0], x[0]), add(x[1], x[1])


def plane_checks():
    count = Counter()
    x, y, z = (E, O), (S, O), (star(S), O)
    points = ((O, O), x, y, z, (O, E), (O, S), (E, E), (E, S), (S, E))
    probes = set(points) | set(map(double, points))
    table = {(a, b): cells(pair(a, b)) for a, b in product(probes, repeat=2)}
    # The two short tables coincide. Their extensions by the doubled row differ.
    for a, b in product(range(2), repeat=2):
        check(table[(x, y)[a], (x, y)[b]] == table[(x, z)[a], (x, z)[b]], 'short table')
    check(pair(x, y) != pair(x, z) and table[double(x), y] != table[double(x), z], 'extension')

    # Try every image of a and 2a matching just the three indicated cells.
    for a, u, t in product(points, probes, probes):
        if (table[a, a], table[double(a), a], table[double(a), double(a)]) == (
                table[u, u], table[t, u], table[t, t]):
            check(t == double(u), 'forced doubling', a, u, t)
            count['forced doubles'] += 1
    for a, b, u, v in product(points, repeat=4):
        if table[a, b] == table[u, v] and table[double(a), b] == table[double(u), v]:
            check(pair(a, b) == pair(u, v), 'recovered pairing', a, b, u, v)
            count['recovered plane readings'] += 1
    phase = (Fraction(-1, 2), Fraction(1, 2))
    for action in (lambda a: (mul(phase, a[0]), a[1]),
                   lambda a: (a[1], mul(star(phase), a[0]))):
        images = {a: action(a) for a in probes}
        for a, b in product(probes, repeat=2):
            check(table[a, b] == cells(pair(images[a], images[b])), 'whole table', a, b)
            count['ordered action checks'] += 1
    for a, b in product(probes, repeat=2):
        ua = star(a[1]), star(a[0])
        vb = star(b[1]), star(b[0])
        check(table[a, b] == cells(pair(vb, ua)), 'reversed tables', a, b)
        count['reversed action checks'] += 1
    return count


def decoder_checks():
    # The example supplies the axis and doubles in coordinates. The comparison
    # below accesses only output labels and calibrated pairs of table entries.
    count = Counter()
    points = ((O, O), (E, O), (O, E), (S, O), (star(S), O), (E, S), (S, E), (E, E))
    scalars = tuple(product(range(-1, 2), repeat=2))

    def outputs(x, y):
        k, _ = cells(pair(x, y))
        return {(k, 0), (k, 1)}  # two different names for every output

    marks = set()
    for u in points:
        marks.update(set.intersection(*(outputs(u, x) for x in points)))
    check(marks == {(E, 0), (E, 1)}, 'constant compact output', marks)

    def signature(x, y):
        return cells(pair(x, y)), cells(pair(double(x), y))

    # A deliberately wider calibration grid includes both exceptional roots.
    for label, _ in sorted(marks):
        unit = (label, O)
        key = {}
        for a in product(range(-16, 17), range(-8, 9)):
            sig = signature((a, O), unit)
            check(sig not in key, 'calibration collision', a)
            key[sig] = a

        def read(x, y):
            return key[signature(x, y)]

        for x, t in product(points, repeat=2):
            check(read(x, t) == pair(x, t), 'table decoding', x, t)
            count['decoded pairs'] += 1
        for a in scalars:
            check(read(unit, (a, O)) == star(a), 'adjoint', a)
            count['decoded adjoints'] += 1
            for x in points:
                true_image = mul(a, x[0]), mul(a, x[1])
                expected = {}
                for t in points:
                    b = read(x, t)
                    d = read(unit, (b, O))
                    expected[t] = read((a, O), (d, O))
                for y in set(points) | {true_image}:
                    hit = all(read(y, t) == expected[t] for t in points)
                    check(hit == (y == true_image), 'scalar action', a, x, y)
                    count['accepted products' if hit else 'rejected products'] += 1
    return count


if __name__ == '__main__':
    print('cells', dict(scalar_checks()))
    print('plane', dict(plane_checks()))
    print('decoder', dict(decoder_checks()))
