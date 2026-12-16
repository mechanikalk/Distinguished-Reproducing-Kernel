"""Exact finite checks of selective reversal. The reciprocal uses coordinates."""
from itertools import product

from examples import O, E, I, neg, star, add, sub, mul, scale, inverse, check
from center_examples import compose, pairing, permutations_of_table, reading

MASK = frozenset((I, neg(I)))
UNIT = (E, O)


def reverse_by_label(table, mask):
    # Interpret U(x,y,z) using candidates from both input orders.
    result = []
    for i, row in enumerate(table):
        out = []
        for j, t in enumerate(row):
            u = table[j][i]
            choices = ({t} if t not in mask else set()) | ({u} if u in mask else set())
            check(len(choices) == 1, 'ambiguous or missing output', i, j)
            out.append(choices.pop())
        result.append(out)
    return result


def sample():
    phases = (E, neg(E), I, neg(I))
    points = set(product((O,) + phases, repeat=2))
    v = sub(I, E)
    for a, b in product(phases, (v, inverse(v))):
        t = mul(a, b)
        points.update(((t, O), (O, t)))
    return sorted(points)


def read_group(table):
    group = permutations_of_table(table)
    identity = tuple(range(len(table)))
    turns = {g for g in group if compose(g, g) != identity and
             compose(compose(g, g), compose(g, g)) == identity and
             all(compose(g, h) == compose(h, g) for h in group)}
    opposites = {compose(g, g) for g in turns}
    check(len(group) == 32 and len(turns) == 2 and len(opposites) == 1, 'point group')
    return group, turns, opposites.pop()


def dual(table, half):
    return [[inverse(z) for z in table[i]] for i in half]


def compare(points, direct):
    table = [[reading(x, y, direct) for y in points] for x in points]
    changed = reverse_by_label(table, MASK)
    data = read_group(changed)
    check(data == read_group(table), 'changed point actions')
    check([points[i] for i in data[2]] == [scale(neg(E), x) for x in points], 'opposite')
    for entries in (table, changed):
        marks = [(points[i], row[0]) for i, row in enumerate(entries) if len(set(row)) == 1]
        check(marks == [((O, O), E)], 'constant rows', marks)
        contacts = {tuple(z == O for z in row) for row in entries}
        check(len(contacts) == len(points), 'contact rows coincide', len(contacts))
    # The two dictionaries test equality of the full partitions of cells.
    forward, backward = {}, {}
    differences = 0
    for i, x in enumerate(points):
        for j, y in enumerate(points):
            z, t = table[i][j], changed[i][j]
            check((z == O) == (t == O), 'changed contact')
            check(forward.setdefault(z, t) == t and backward.setdefault(t, z) == z, 'partition')
            check((z != t) == (z in MASK), 'change outside mask', z, t)
            if i == j or star(z) == z:
                check(t == z, 'diagonal or fixed label')
            # The point on the scalar axis may be outside this finite sample.
            a = (pairing(x, y), O)
            k = reading(a, UNIT, direct)
            u = reading(UNIT, a, direct) if k in MASK else k
            check(k == z and u == t, 'unit column', x, y)
            differences += z != t
    check(differences > 0, 'vacuous change')
    print('compact' if direct else 'partner', len(points)**2, 'cells,', differences,
          'changed,', len(forward), 'distinct outputs,', len(data[0]), 'actions')
    return table, changed, data


def turn_trials(points):
    # The rotated input may leave the grid. Even allowing either order
    # independently at that input, a wrong initial orientation must fail.
    shifts = {add(E, pairing(x, y)) for x in points for y in points}
    tests, pairs = [], set()
    for a in shifts:
        x, y = (sub(a, E), O), (sub(mul(I, a), E), O)
        r, rev = reading(x, UNIT, True), reading(UNIT, x, True)
        s, alt = reading(y, UNIT, True), reading(UNIT, y, True)
        check(mul(neg(I), r) == s and rev == star(r) and alt == star(s), 'turn law')
        if r != rev:
            pairs.add(min(r, rev))
            check(mul(neg(I), rev) not in (s, alt), 'reversal survived', a)
        tests.append((r, rev, s, alt))
    winners = []
    for bits in product((False, True), repeat=len(pairs)):
        mask = {z for t, flip in zip(sorted(pairs), bits) if flip for z in (t, star(t))}
        if all(mul(neg(I), rev if r in mask else r) in (s, alt) for r, rev, s, alt in tests):
            winners.append(mask)
    check(winners == [set()], 'unexpected orientations', winners)
    print(len(tests), 'shifted scalars,', 2**len(pairs), 'reversals, only the original passed')


def trials():
    points = sample()
    turn_trials(points)
    k, u, left = compare(points, True)
    l, v, right = compare(points, False)
    check(left == right, 'faces disagree on the group')
    for source, target, g, h in ((u, v, left, right), (v, u, right, left)):
        image = dual(source, g[2])
        check(image == target, 'partner mismatch')
        check(dual(image, h[2]) == source, 'second application')
    x = points.index((sub(I, E), O))
    y = left[2][x]
    e = points.index(UNIT)
    check((k[x][e], u[x][e], l[y][e], v[y][e]) == (neg(I), I, I, neg(I)), 'changed pair')
    check(u[e][e] != O and v[e][e] == O, 'distinct contacts')
    # A second nonreal output survives. A different reversal that is closed
    # under conjugation alone need not give the same reversal on its partner.
    a = (sub((0, 2), E), O)
    b = scale(neg(E), a)
    probe = (a, b, UNIT)
    small = [[[reading(c, d, face) for d in probe] for c in probe] for face in (True, False)]
    t = small[0][0][2]
    check(t == (0, -8) and reverse_by_label(small[0], MASK)[0][2] == t != small[0][2][0],
          'global transpose')
    bad_mask = {t, star(t)}
    p, q = [reverse_by_label(table, bad_mask) for table in small]
    check(inverse(t) == small[1][1][2] and inverse(p[0][2]) != q[1][2], 'negative control')
    print('Both round trips passed. The nonreciprocal mask failed partner compatibility.')


if __name__ == '__main__':
    trials()
