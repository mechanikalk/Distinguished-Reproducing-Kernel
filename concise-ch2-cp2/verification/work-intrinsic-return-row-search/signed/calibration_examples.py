"""Finite trials of contact calibration over Q(s), s² = -3. Pure Python."""
from collections import Counter
from itertools import product

from cell_examples import E, O, add, check, cube, inv0, mul, pair
from face_examples import ZERO, UNIT, OTHER, incidence, neg, opposite, sample


def scale(r, x):
    return mul(r, x[0]), mul(r, x[1])


def move(r, x, y, v):
    u = scale(mul(r, pair(v, y)), x)
    return add(v[0], u[0]), add(v[1], u[1])


def det(u, v):
    return add(mul(u[0], v[1]), neg(mul(u[1], v[0])))


def output(r, loop):
    def table(x, y):
        a = opposite(x) if loop else x
        u, v = move(r, a, y, UNIT), move(r, a, y, OTHER)
        d = det(u, v)
        reading = det(scale(d, u), scale(d, v))
        check(reading == cube(add(E, mul(r, pair(a, y)))), 'area', r, a, y)
        return inv0(reading) if loop else reading
    return table


def trials():
    two = add(E, E)
    half = inv0(two)
    coefficients = (O, E, neg(E), two, neg(two), half, neg(half))
    points = sample() + tuple((a, O) for a in coefficients[3:])
    pairs = tuple(product(points, repeat=2))
    count = Counter()
    for sign in (E, neg(E)):
        def contact(x, y):
            return add(E, mul(sign, pair(x, y))) == O

        loop = contact(UNIT, UNIT)
        old = {(x, y) for x, y in pairs if contact(x, y)}
        check(old and (ZERO, UNIT) not in old, 'original relation')
        for r in coefficients:
            constant, link = incidence(output(r, loop))
            result = set()
            for x in points:
                check(bool(constant(x)) == (scale(r, x) == ZERO), 'constant', r, x)
            for x, y in pairs:
                hit = link(x, y)
                check(hit == (r == O or contact(scale(r, x), y)), 'scaled link', r, x, y)
                if hit:
                    result.add((x, y))
                count['ordered tests'] += 1
            exact = old == result
            full = len(result) == len(pairs)
            cycle = move(r, opposite(UNIT), UNIT, UNIT) == ZERO
            check(exact == (r == E) == cycle, 'unit', r)
            check(exact == (bool(old & result) and not full), 'shared and missing', r)
            check(exact == (result <= old), 'no extra', r)
            check((old < result) == full == (r == O), 'strict growth', r)
            if full:
                count['universal'] += 1
            elif exact:
                count['exact'] += 1
            else:
                check(result and not old & result, 'disjoint', r)
                count['disjoint'] += 1

        # Using the opposite readout at scale -1 reproduces incidence
        # even though the response fails the negative-unit cycle test.
        _, wrong = incidence(output(neg(E), not loop))
        check(old == {(x, y) for x, y in pairs if wrong(x, y)}, 'switched readout')
        check(move(neg(E), opposite(UNIT), UNIT, UNIT) != ZERO, 'failed cycle')
        count['false returns without loop test'] += 1
    check(count['exact'] == count['universal'] == 2 and count['disjoint'] == 10, count)
    return count


if __name__ == '__main__':
    print('contact calibration', dict(trials()))
