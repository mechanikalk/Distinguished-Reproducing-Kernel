"""Exact, finite tests for exchange of the two arguments of a response.
The response is supplied by coordinates. No field is inferred from a finite grid.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product

from examples import E, I, O, add, check, inverse, mul, neg, norm, scale, star, sub
from center_examples import pairing, reading
from converse_examples import UNIT, dual, read_group, sample
from feedback_examples import move
from length_examples import projected_input

F = (O, E)


def exchanges(x, y, e, f, respond=lambda a, b, u: move(a, b, u, E)):
    """Use the response, subtraction and the frame. No table values are used."""
    b = tuple(sub(t, u) for t, u in zip(y, e))
    u = respond(e, b, x)
    check(respond(b, e, e) == y, 'first adjoint')
    d = scale(neg(E), f)
    projected = respond(d, f, u)
    check(respond(f, d, e) == e, 'second adjoint')
    return (u, e), (projected, e)


def scalar(point, e):
    a = mul(point[0], inverse(e[0]))
    check(scale(a, e) == point, 'terminal point off axis')
    return a


def classes(points):
    # Keep repeated names separate until an actual exchange connects them.
    # Components are built without using contact values or comparison labels.
    parent = {}

    def root(v):
        parent.setdefault(v, v)
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v

    def join(a, b):
        parent[root(a)] = root(b)

    a, b = Fraction(3, 5), Fraction(4, 5)
    frames = [(UNIT, F), (((a, 0), (0, b)), ((0, b), (a, 0)))]
    names = list(product(range(2), repeat=2))
    for e, f in frames:
        for x, y in product(points, repeat=2):
            mid, final = exchanges(x, y, e, f)
            for name in names:
                join(((x, y), name), (mid, (0, 0)))
                join((mid, (0, 0)), (final, name))

    by_class, by_scalar = {}, {}
    for pair in product(points, repeat=2):
        for name in names:
            component = root((pair, name))
            z = pairing(*pair)
            check(by_class.setdefault(component, z) == z, 'unequal pairings joined')
            check(by_scalar.setdefault(z, component) == component, 'equal pairings separated')
        for e, f in frames:
            _, final = exchanges(*pair, e, f)
            check(scalar(final[0], e) == z, 'choice of frame')
    # Read conjugation by swapping inputs. Read multiplication by pairing
    # with the conjugated second scalar. These tests can leave the grid.
    for e, f in frames:
        def label(x, y):
            return scalar(exchanges(x, y, e, f)[1][0], e)
        for a, b in product(by_scalar, repeat=2):
            c = label(e, scale(b, e))
            check(c == star(b) and label(scale(a, e), scale(c, e)) == mul(a, b),
                  'scalar action', a, b)
    print(len(points)**2 * len(names), 'named positions,', len(by_class), 'classes,',
          len(frames), 'frames,', len(frames)*len(by_scalar)**2, 'scalar products')


def altered(x, y, direct):
    z = reading(x, y, direct)
    if pairing(x, x) != E and pairing(y, y) != E:
        return star(z)
    return z


def stress(points, direct):
    original = [[reading(x, y, direct) for y in points] for x in points]
    changed = [[altered(x, y, direct) for y in points] for x in points]
    group = read_group(changed)
    check(group == read_group(original), 'point symmetries')

    def incidence(entries):
        return projected_input(points, [[frozenset([t]) for t in row] for row in entries])

    check(incidence(original) is not None and incidence(changed) == incidence(original),
          'constant row or contacts')
    errors = detected = fails_first = fails_second = 0
    for i, x in enumerate(points):
        for j, y in enumerate(points):
            z, t = original[i][j], changed[i][j]
            check(norm(z) == norm(t) and changed[j][i] == star(t), 'modulus or adjoint')
            if i == j or y == UNIT:
                check(t == z, 'diagonal or unit column')
            mid, final = exchanges(x, y, UNIT, F)
            check(z == reading(*mid, direct) == reading(*final, direct), 'valid exchange')
            u, v = altered(*mid, direct), altered(*final, direct)
            check(v == z, 'wrong terminal label')
            fails_first += t != u
            fails_second += u != v
            errors += t != z
            detected += (t != u or u != v)
    check(errors and detected == errors, 'wrong number of rejected positions')
    print('compact' if direct else 'partner', errors, 'departures,',
          fails_first, 'first and', fails_second, 'second exchange failures')
    return changed, group[2]


def undo(x, y, w):
    # Solve w = v + h(v,y) x for v. Check the inverse on actual data.
    q = add(E, pairing(x, y))
    check(q != O, 'singular label')
    return move(x, y, w, neg(inverse(q)))


def reversible(points):
    # One common supply of scalar probes for the whole finite experiment.
    # A probe or an intermediate vector can lie outside the input grid.
    readings = {pairing(x, y) for x, y in product(points, repeat=2)}
    probes = {star(inverse(h)) for h in readings if h != O}
    probes |= {neg(t) for t in probes}
    live = quiet = transverse = challenged = 0
    for x, y in product(points, repeat=2):
        hits = {pairing(x, scale(t, y)) for t in probes}
        check((E in hits) == (neg(E) in hits) == (pairing(x, y) != O), 'quiet test', x, y)
        if E not in hits:
            quiet += 1
            for direct in (True, False):
                check(reading(x, y, direct) == E, 'orthogonal output')
            continue
        live += 1
        if pairing(y, UNIT) == O:
            k = tuple(add(a, b) for a, b in zip(UNIT, y))
            transverse += 1
        else:
            k = UNIT
        d = tuple(sub(a, b) for a, b in zip(y, UNIT))
        u = move(k, d, x, E)
        check(move(d, k, UNIT, E) == y, 'first exchange')
        a = pairing(u, UNIT)
        check(a != O, 'live axis reading')
        axis = scale(a, UNIT)
        b = tuple(sub(i, j) for i, j in zip(axis, u))
        c = scale(inverse(a), b)
        check(move(c, UNIT, u, E) == axis and move(UNIT, c, UNIT, E) == UNIT,
              'second exchange')
        for i, j, v, w in ((k, d, x, u), (d, k, UNIT, y), (c, UNIT, u, axis),
                           (UNIT, c, UNIT, UNIT)):
            check(undo(i, j, w) == v and move(i, j, undo(i, j, F), E) == F,
                  'two-sided inverse on tested inputs')
        check((x == (O, O)) == (u == (O, O)) == (axis == (O, O)), 'origin flag')
        for direct in (True, False):
            check(reading(x, y, direct) == reading(u, UNIT, direct)
                  == reading(axis, UNIT, direct), 'reversible readings')
        challenged += altered(x, y, True) != altered(u, UNIT, True)
    blank = (O, O)
    check(pairing(UNIT, blank) == pairing(blank, UNIT) and UNIT != blank, 'separate origin flag')
    check(transverse and quiet and live and challenged, 'vacuous tests')
    print(live, 'nonzero pairings,', quiet, 'orthogonal,', transverse, 'transverse pivots,',
          4*live, 'inverse checks,', challenged, 'alterations detected by reversible moves')


def rebuilt_trial(points):
    # The first pass samples the externally supplied response. The rebuilt
    # one then uses labels as its only source of products and adjoints.
    @lru_cache(maxsize=2048)
    def label(x, y):
        return scalar(exchanges(x, y, UNIT, F)[1][0], UNIT)

    def coordinate(a, x, t):
        c = label(x, t)
        d = label(UNIT, (c, O))
        return label((a, O), (d, O))

    def rebuilt(x, y, v):
        a = label(v, y)
        b = (coordinate(a, x, UNIT), coordinate(a, x, F))
        return tuple(add(i, j) for i, j in zip(v, b))

    count = 0
    for x, y in product(points, repeat=2):
        before = exchanges(x, y, UNIT, F)
        after = exchanges(x, y, UNIT, F, rebuilt)
        check(after == before, 'rebuilt generators', x, y)
        check(scalar(after[1][0], UNIT) == label(x, y), 'second-pass label', x, y)
        v = (add(x[0], I), sub(x[1], E))
        u = rebuilt(x, y, v)
        check(u == move(x, y, v, E), 'rebuilt movement', x, y, v)
        b = tuple(sub(t, s) for t, s in zip(u, v))
        for t in (x, y):
            check(label(b, t) == coordinate(label(v, y), x, t), 'other direction')
        count += 1
    print(count, 'unchanged second-pass labels,', 5*count, 'reconstructed responses')
    label.cache_clear()


def trials():
    points = sample()
    classes(points)
    reversible(points)
    rebuilt_trial(points)
    compact, half = stress(points, True)
    other, reverse = stress(points, False)
    check(half == reverse and dual(compact, half) == other and dual(other, half) == compact,
          'coordinate return')
    # The two steps cannot just be dropped individually. In each case
    # the altered comparison is constant across the remaining step.
    x, y = (I, I), (E, E)
    mid, final = exchanges(x, y, UNIT, F)
    check((x, y) != mid and mid != final, 'two distinct steps')
    check(mid[1] == final[1] != y, 'second step leaves the right argument fixed')
    check(x[1] == mid[0][1] != final[0][1], 'first step leaves transverse component fixed')


if __name__ == '__main__':
    trials()
