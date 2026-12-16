"""Exact tests of comparison by contact sections. No Lean or Lake invocation."""
from fractions import Fraction
from itertools import product

from examples import E, O, I, add, check, inverse, mul, neg, scale, star
from center_examples import compose, pairing, reading
from converse_examples import UNIT, read_group, sample
from chart_examples import BASE, F, action, lift, plus


def finite_plane():
    # The finite plane tests the section argument only. It cannot satisfy
    # all the hypotheses on the recovered scalar field.
    pts = list(product(range(3), repeat=2))
    ids = list(range(len(pts)))
    index = {x: i for i, x in enumerate(pts)}

    def multiple(t, i):
        return index[tuple(t * a % 3 for a in pts[i])]

    def apply(m, i):
        a, b, c, d = m
        x, y = pts[i]
        return index[((a*x+b*y) % 3, (c*x+d*y) % 3)]

    contacts = [tuple((a*x+b*y) % 3 == 2 for x, y in pts) for a, b in pts]
    names = {c: i for i, c in enumerate(contacts)}
    check(len(names) == len(pts), 'duplicate finite rows')
    # Infer radial pairs from incidence, without feeding in coordinates,
    # alternating products or orthogonal motions.
    radial = [[i == j or not any(r and s for r, s in zip(contacts[i], contacts[j]))
               for j in ids] for i in ids]
    allowed = [[r for r in contacts if not any(a and b for a, b in zip(r, radial[i]))]
               for i in ids]
    count = 0
    sections = []
    for cols in product(*allowed):
        count += 1
        if all(row in names for row in zip(*cols)):
            sections.append(tuple(zip(*cols)))
    check(count == 6561 and len(sections) == 3, 'section enumeration')
    check(sum(not any(map(any, r)) for r in sections) == 1, 'empty predicate')
    live = [r for r in sections if any(map(any, r))]
    # The alternating product is used only as an independent comparison.
    labels = {}
    for i, (a, b) in enumerate(pts):
        for j, (x, y) in enumerate(pts):
            code = tuple(r[i][j] for r in sections)
            d = (a*y - b*x) % 3
            check(labels.setdefault(code, d) == d, 'incomplete sections')
    check(len(labels) == 3 and set(labels.values()) == {0, 1, 2}, 'wrong partition')
    tests = 0
    for r in live:
        turn = [names[col] for col in zip(*r)]
        check(sorted(turn) == ids, 'images')
        for i in ids:
            check(turn[turn[i]] == multiple(-1, i), 'square')
            for j in ids:
                check(contacts[i][j] == contacts[turn[i]][turn[j]], 'motion')
        lookup = {row: i for i, row in enumerate(r)}
        check(len(lookup) == len(pts), 'incomplete rows')
        for m in product(range(3), repeat=4):
            image = [apply(m, i) for i in ids]
            for i in ids:
                row = tuple(r[image[i]][image[k]] for k in ids)
                result = lookup[row]
                a, b, c, d = m
                check(result == multiple(a*d-b*c, i), 'one row', m, i)
                tests += 1
    print('F3 plane:', count, 'one-sided choices,', len(sections), 'bilateral,',
          len(live), 'live,', tests, 'matrix and row checks')


def turn(x, phase):
    return scale(phase, (star(x[1]), neg(star(x[0]))))


def hit(x, y, phase):
    return pairing(x, turn(y, phase)) == neg(E)


def contact_scale(x, y, phase):
    # h(x,Jy) is linear in y. Find the multiple of y that contacts x.
    offset = pairing(x, turn(y, phase))
    if offset == O:
        return None
    k = neg(inverse(offset))
    check(hit(x, scale(k, y), phase), 'missed contact')
    return k


def recover(r, s, phase, direct):
    # r,s are the images of the two basis points. Match occupied
    # positions on the second axis. No power or area formula is used.
    target = contact_scale(r, s, phase)
    base = contact_scale(UNIT, F, phase)
    check(base is not None, 'no unit contact')
    if target is None:
        check(not hit(r, r, phase) and not hit(r, s, phase), 'blank row')
        return O, base
    if direct:
        z = contact_scale(UNIT, scale(target, F), phase)
        k = target
    else:
        z = contact_scale(r, scale(base, s), phase)
        k = base
    check(z is not None, 'lost contact')
    return z, k


def gaussian_plane():
    points = sample()
    phases = (E, I, (Fraction(3, 5), Fraction(4, 5)))
    total = zero = wrong = 0
    for phase in phases:
        for x in points:
            u = turn(x, phase)
            check(turn(u, phase) == scale(neg(E), x), 'square')
            check(pairing(x, u) == O, 'orthogonality')
            check(turn(scale(I, x), phase) == scale(neg(I), u), 'adjoint scale')
            for y in points:
                v = turn(y, phase)
                check(pairing(v, u) == pairing(x, y), 'reversed pairing')
                for direct in (True, False):
                    check(reading(v, u, direct) == reading(x, y, direct), 'reversed tables')
    for sign in (1, -1):
        direct = sign == 1
        for y in points:
            center = (E, *y)
            basis = (BASE, lift(UNIT, center, sign), lift(F, center, sign))
            for x in points:
                r, s = (action(x, basis, seed) for seed in basis[1:])
                for phase in phases:
                    z, t = recover(r, s, phase, direct)
                    check(z == reading(x, y, direct), 'reading', phase, x, y, sign)
                    if z == O:
                        check(r == s == (O, O), 'boundary action')
                        zero += 1
                    a, b = (E, z) if direct or z == O else (z, E)
                    for m, n in ((O, t), (I, t), (E, O), (O, add(t, E))):
                        k = (m, n)
                        bk = plus(scale(m, r), scale(n, s))
                        check(hit(scale(b, UNIT), k, phase) == hit(scale(a, r), bk, phase),
                              'full row probe', x, y, phase, m, n)
                    # At the matched contact changing just the output by
                    # one must fail. At zero test the inverse separately.
                    aa, bb = (E, add(z, E)) if direct else (add(z, E), E)
                    check(hit(scale(bb, UNIT), scale(t, F), phase) !=
                          hit(scale(aa, r), scale(t, s), phase), 'changed output')
                    wrong += 1
                    total += 1
    print('Gaussian plane:', total, 'readings over', len(phases), 'motions,',
          zero, 'zero readings,', wrong, 'altered outputs rejected')


def reversing_permutations(table):
    # Only the entries of one table are provided to this search.
    ids = range(len(table))
    same_diagonal = [[j for j in ids if table[i][i] == table[j][j]] for i in ids]
    order = sorted(ids, key=lambda x: len(same_diagonal[x]))
    images = {}
    used = set()

    def search(pos):
        if pos == len(order):
            yield tuple(images[x] for x in ids)
            return
        i = order[pos]
        for j in same_diagonal[i]:
            if j in used:
                continue
            if any(table[i][a] != table[b][j] or table[a][i] != table[j][b]
                   for a, b in images.items()):
                continue
            images[i] = j
            used.add(j)
            yield from search(pos + 1)
            used.remove(j)
            del images[i]

    return set(search(0))


def cycle_tests():
    points = sample()
    for direct in (True, False):
        table = [[reading(x, y, direct) for y in points] for x in points]
        group, central, half = read_group(table)
        reversed_actions = reversing_permutations(table)
        selected = {g for g in reversed_actions if compose(g, g) == half}
        # Use coordinates only after selecting the motions.
        expected = {tuple(points.index(turn(x, phase)) for x in points)
                    for phase in (E, I, neg(E), neg(I))}
        check(len(reversed_actions) == len(group) and selected == expected, 'joint selection')
        perpendicular = {g for g in reversed_actions
                         if all(pairing(x, points[g[i]]) == O for i, x in enumerate(points))}
        check(perpendicular == selected, 'perpendicular iff square among reversals')
        for j in selected:
            for i in central:
                check(compose(i, j) == compose(half, compose(j, i)), 'anticommutation')
        check(reversed_actions - selected, 'reversal alone')
        check(all(compose(g, g) == half and g not in reversed_actions for g in central),
              'square alone')
        print('compact' if direct else 'partner', len(reversed_actions), 'reversals,',
              len(selected), 'selected,', len(central)*len(selected), 'anticommuting pairs')


def controls():
    # The original contact predicate itself has both kinds of section.
    # It is irreflexive here. It does not vanish on all aligned pairs.
    # At (e,e) the compact chart sends e to 4e. Without the turn,
    # comparison gives 16e, while comparison after the turn gives 8e.
    center = (E, *UNIT)
    basis = (BASE, lift(UNIT, center, 1), lift(F, center, 1))
    r, s = (action(UNIT, basis, seed) for seed in basis[1:])
    check(r == scale((4, 0), UNIT), 'first column')
    output, _ = recover(r, s, E, True)
    k = scale((Fraction(-1, 8), 0), UNIT)
    check(pairing(scale(output, UNIT), k) == neg(E), 'correct contact')
    check(pairing(r, scale(k[0], r)) != neg(E), 'ordinary contact fails')
    check(pairing(r, r) == (16, 0) and output == (8, 0), 'ordinary reading')
    print('Aligned-pair control: 16 instead of 8 without perpendicularity')


if __name__ == '__main__':
    finite_plane()
    gaussian_plane()
    cycle_tests()
    controls()
