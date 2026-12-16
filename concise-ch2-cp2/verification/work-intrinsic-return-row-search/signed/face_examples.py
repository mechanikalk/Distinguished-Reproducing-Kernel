"""Finite coordinate controls for single-table return. No Lean or external packages."""
from collections import Counter
from functools import lru_cache
from itertools import product

from cell_examples import E, O, S, add, check, cube, inv0, mul, pair, star


ZERO, UNIT, OTHER = (O, O), (E, O), (O, E)


def neg(z):
    return -z[0], -z[1]


def opposite(x):
    return neg(x[0]), neg(x[1])


def compact(x, y):
    return cube(add(E, pair(x, y)))


def partner(x, y):
    return inv0(cube(add(E, neg(pair(x, y)))))


def mate(table):
    # The finite control supplies opposite and reciprocal by coordinates.
    # Only one input table is available inside this operation.
    def result(x, y):
        return inv0(table(opposite(x), y))
    return result


def names(point):
    return frozenset(((point, 0), (point, 1)))


def sample():
    scalars = (O, E, neg(E), S, neg(S))
    return tuple(product(scalars, repeat=2))


def incidence(table):
    # A possible output can lie outside sample(). Test its row too.
    probes = (ZERO, UNIT, opposite(UNIT), OTHER, opposite(OTHER))

    @lru_cache(maxsize=1024)
    def constant(x):
        common = names((table(x, ZERO), O))
        for y in probes[1:]:
            common = common.intersection(names((table(x, y), O)))
        return common

    def link(x, y):
        return bool(constant((table(x, y), O)) or constant((table(y, x), O)))
    return constant, link


def table_checks():
    points = sample()
    count = Counter()
    for table, actual, loop in ((compact, partner, False), (partner, compact, True)):
        constant, contact = incidence(table)
        marks = {(j, i) for x in points for j in names(x) for i in constant(x)}
        check(marks == set(product(names(ZERO), names(UNIT))), 'constant rows', marks)
        count['zero/unit name pairs'] += len(marks)
        reconstructed = mate(table)
        returned = mate(reconstructed)
        _, dual = incidence(reconstructed)
        for _, (i, _) in marks:
            check(contact(i, i) == loop and dual(i, i) != loop, 'unit order')
        for x, y in product(points, repeat=2):
            t, u = table(x, y), reconstructed(x, y)
            check(u == actual(x, y), 'other face', x, y)
            check(returned(x, y) == t, 'second return', x, y)
            check(contact(x, y) == (t == O), 'zero incidence', x, y)
            check(dual(x, y) == contact(x, opposite(y)), 'change of polarity', x, y)
            count['ordered cell returns'] += 1
            count['zero inputs'] += t == O
            count['zero outputs'] += u == O
            count['missing opposite detected'] += inv0(t) != u
            count['missing inversion detected'] += table(opposite(x), y) != u
            check(inv0(table(x, opposite(y))) == u, 'equivalent opposite slot', x, y)
            count['second slot agrees'] += 1
            count['transposed comparison detected'] += inv0(table(opposite(y), x)) != u
            count['distinct face entries'] += t != u
    check(count['zero inputs'] == count['zero outputs'] > 0, count)
    check(count['ordered cell returns'] == 2*len(points)**2 and all(count.values()), count)
    return count


def displacement_checks():
    points = sample()
    count = Counter()
    for sign in (E, neg(E)):
        def contact(x, y):
            return add(E, mul(sign, pair(x, y))) == O

        def step(x):
            return add(E, mul(sign, x[0])), mul(sign, x[1])

        def opposite_step(x):
            return step(opposite(x))

        check(step(ZERO) == opposite_step(ZERO) == UNIT, 'fixed mark')
        for x in points:
            u, v = step(x), opposite_step(x)
            check(contact(x, UNIT) == (u[0] == O), 'original incidence', x)
            check(contact(x, opposite(UNIT)) == (v[0] == O), 'flipped incidence', x)
            count['displacements'] += 1
            count['unchanged motion fails'] += contact(x, opposite(UNIT)) != (u[0] == O)
            if v[0] != O:
                t = star(mul(sign, inv0(v[0]))), O
                check(contact(v, opposite(t)), 'first axis hit', x)
                count['first axis hits'] += 1
            elif v[1] != O:
                t = O, star(mul(sign, inv0(v[1])))
                check(contact(v, opposite(t)), 'second axis hit', x)
                count['second axis hits'] += 1
            else:
                check(mul(x[0], x[0]) == E and x[1] == O, 'incoming period', x)
                count['incoming periods'] += 1
    check(all(count.values()), count)
    return count


if __name__ == '__main__':
    print('single face', dict(table_checks()))
    print('polarity', dict(displacement_checks()))
