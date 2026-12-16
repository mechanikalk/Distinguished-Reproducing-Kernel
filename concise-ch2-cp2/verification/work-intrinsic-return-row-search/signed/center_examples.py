"""Recover finite symmetries by ordered cells, then test their geometric meaning."""
from collections import Counter
from itertools import permutations, product

from examples import O, E, I, neg, star, add, sub, mul, cube, scale, inverse, check


def pairing(x, y):
    return add(mul(x[0], star(y[0])), mul(x[1], star(y[1])))


def reading(x, y, direct):
    h = pairing(x, y)
    return cube(add(E, h)) if direct else inverse(cube(sub(E, h)))


def permutations_of_table(table):
    # No coordinates or group generators are used in this search.
    ids = range(len(table))
    options = [[y for y in ids if table[x][x] == table[y][y]] for x in ids]
    order = sorted(ids, key=lambda x: len(options[x]))
    used, current = set(), {}

    def search(pos):
        if pos == len(order):
            yield tuple(current[i] for i in ids)
            return
        x = order[pos]
        for y in options[x]:
            if y in used or any(table[x][u] != table[y][v] or table[u][x] != table[v][y]
                                for u, v in current.items()):
                continue
            current[x] = y
            used.add(y)
            yield from search(pos + 1)
            used.remove(y)
            del current[x]

    return set(search(0))


def compose(f, g):
    return tuple(g[y] for y in f)


def group_tests(points, direct, real):
    ids = range(len(points))
    table = [[reading(x, y, direct) for y in points] for x in points]
    group = permutations_of_table(table)
    identity = tuple(ids)
    check(len(group) == (8 if real else 32), 'order', len(group))
    center = {r for r in group if all(compose(r, s) == compose(s, r) for s in group)}
    check(len(center) == (2 if real else 4), 'center')
    squares = {r: compose(r, r) for r in group}
    four = {r for r, s in squares.items() if s != identity and squares[s] == identity}
    turns = center & four
    check(four - center, 'period alone must leave noncentral choices')
    if real:
        check(not turns, 'real restriction admits a central quarter-turn')
        return group, len(four), None
    check(len(turns) == 2, 'selected count')
    target = {tuple(points.index(scale(a, x)) for x in points) for a in (I, neg(I))}
    check(turns == target, 'selected actions')
    common = {squares[r] for r in turns}
    check(len(common) == 1, 'common square')
    half = common.pop()
    zeros = [i for i in ids if half[i] == i]
    check([points[i] for i in zeros] == [(O, O)], 'origin')
    axes = {}
    for i, x in enumerate(points):
        check(points[half[i]] == scale(neg(E), x), 'opposite')
        fixed = [s for s in group if s[i] == i]
        axes[i] = frozenset(j for j in ids if all(s[j] == j for s in fixed))
        for j, y in enumerate(points):
            perpendicular = any(s[j] == half[j] for s in fixed)
            check(perpendicular == (pairing(x, y) == O), 'orthogonal', x, y)
            check((j in axes[i]) == any(y == scale(a, x) for a in (O, E, neg(E), I, neg(I))),
                  'line', x, y)
    # Extract the constant-row output and the zero-contact graph by cells.
    marks = [(i, row[0]) for i, row in enumerate(table) if len(set(row)) == 1]
    check(marks == [(zeros[0], E)], 'marks', marks)
    zero = points[zeros[0]][0]
    hits = [[t == zero for t in row] for row in table]
    return group, len(four), (half, axes, hits, table)


def paired_motions(points, axes, hits):
    # On this sample all nonzero rays have four representatives.
    # Two coordinate rays suffice to pin down a point by contacts.
    ids = range(len(points))
    z = points.index((O, O))
    rays = [sorted(axes[points.index(x)] - {z}) for x in ((E, O), (O, E))]
    frame = rays[0] + rays[1]
    by_contacts = {tuple(hits[x][y] for y in frame): x for x in ids}
    check(len(by_contacts) == len(points), 'unresolved contacts')

    def other(images):
        # All maps are permutations. Forward preservation of this finite
        # incidence graph implies reflection of every incidence as well.
        inv = dict(zip(images, frame))
        out = []
        for x in ids:
            key = tuple(hits[x][inv[y]] for y in frame)
            u = by_contacts.get(key)
            if u is None or axes[x] != axes[u]:
                return None
            out.append(u)
        return tuple(out) if len(set(out)) == len(points) else None

    found = set()
    for a, b in product(permutations(rays[0]), permutations(rays[1])):
        j = other(a + b)
        if j is None:
            continue
        h = other(tuple(j[x] for x in frame))
        if h is None or tuple(h[x] for x in frame) != a + b:
            continue
        if all(not hits[x][y] or hits[h[x]][j[y]] for x, y in product(ids, repeat=2)):
            found.add((h, j))
    return found


def recover_second(points, direct, data):
    # Nonunit changes of scale leave the finite grid. Test those witnesses
    # on exact rational coordinates, separately from permutation search.
    half, _, _, table = data
    outputs = {t for row in table for t in row}
    reciprocal = {O: O}
    for t in outputs - {O}:
        b = inverse(star(t))
        h = [scale(t, x) for x in points]
        j = [scale(b, y) for y in points]
        check(all(reading(x, y, direct) == table[i][l]
                  for i, x in enumerate(h) for l, y in enumerate(j)), 'paired readings', t)
        z = inverse(t)
        check(mul(t, z) == E and mul(b, star(t)) == E, 'return to unit', t)
        reciprocal[t] = z
    counts = Counter()
    for i, x in enumerate(points):
        for j, y in enumerate(points):
            t = table[half[i]][j]
            check(reciprocal[t] == reading(x, y, not direct), 'missing face', x, y)
            counts['entries'] += 1
            counts['zeros'] += t == O
    return counts


def trials():
    for real, alphabet in ((True, (O, E, neg(E))), (False, (O, E, neg(E), I, neg(I)))):
        points = tuple(product(alphabet, repeat=2))
        results = [group_tests(points, direct, real) for direct in (True, False)]
        check(results[0][:2] == results[1][:2], 'groups must agree')
        group, order_four, _ = results[0]
        print(len(points), 'points, each face:', len(group), 'actions,', order_four,
              'exact period four,', 0 if real else 2, 'central period four')
        if real:
            continue
        counts = Counter()
        for direct, (_, _, data) in zip((True, False), results):
            half, axes, hits, _ = data
            found = paired_motions(points, axes, hits)
            phase = {tuple(points.index(scale(a, x)) for x in points) for a in alphabet[1:]}
            check(found == {(p, p) for p in phase}, 'motion pairs', len(found))
            counts.update(recover_second(points, direct, data))
            counts['pairs'] += len(found)
            counts['line and perpendicular tests'] += len(points)**2
        print(dict(counts))


if __name__ == '__main__':
    trials()
