"""Finite coordinate checks for reading either face in either direction."""
from collections import Counter
from functools import lru_cache
from itertools import product

from calibration_examples import output, scale
from cell_examples import E, O, S, add, check, inv0, mul, pair
from face_examples import ZERO, UNIT, compact, incidence, mate, names, neg, partner, sample


HALF = inv0(add(E, E))
POINTS = sample() + tuple(scale(HALF, p) for p in sample() if p != ZERO)


def norm(x):
    a, b = pair(x, x)
    check(b == 0 and a >= 0, 'diagonal', x)
    return a


def resolve(table, count):
    # The selector takes no coefficient, sign, or comparison with a target table.
    # Coordinates here supply the ball, the scalar inclusion and reciprocal.
    constant, _ = incidence(table)
    marks = {(j, i) for x in POINTS for j in names(x) for i in constant(x)}
    check(marks == set(product(names(ZERO), names(UNIT))), 'constant row')
    decisions = set()
    for (zero, _), (unit, _) in marks:
        bound = norm(unit)
        check(norm((table(zero, zero), O)) == bound, 'origin on the boundary')
        for a in POINTS:
            if a != zero and norm(a) < bound:
                size = norm((table(a, a), O))
                check(size != bound, 'boundary at live point', a)
                decisions.add(size < bound)
                count['witness tests'] += 1
    check(len(decisions) == 1, 'inconsistent or absent decision', decisions)
    invert = decisions.pop()

    @lru_cache(maxsize=4096)
    def fixed(x, y):
        z = table(x, y)
        return inv0(z) if invert else z
    return fixed, invert


def resolution():
    count = Counter()
    for r, reverse in product((E, neg(E)), (True, False)):
        raw = lru_cache(maxsize=4096)(output(r, reverse))
        fixed, changed = resolve(raw, count)
        again, repeat = resolve(fixed, count)
        check(changed == (r == neg(E)) and not repeat, 'wrong response')
        expected, other = (partner, compact) if reverse != changed else (compact, partner)
        _, old = incidence(raw)
        _, new = incidence(fixed)
        dual = mate(fixed)
        for x, y in product(POINTS, repeat=2):
            v, t = raw(x, y), fixed(x, y)
            check(old(x, y) == new(x, y) == (v == O), 'changed incidence')
            check(t == expected(x, y) == again(x, y), 'resolved cell', x, y)
            check(dual(x, y) == other(x, y), 'dual', x, y)
            check((inv0(t) if changed else t) == v, 'entrywise alternative')
            count['ordered cells'] += 1
            count['zero cells'] += t == O
            count['changed entries'] += t != v
    check(count['changed entries'] > 0 and count['zero cells'] > 0, count)
    return count


def mutation():
    # Keep all diagonals and both contact directions. Change one conjugate
    # pair of off-diagonal entries. This must fail the full readout test.
    y = (mul(S, HALF), O)
    edits = {(UNIT, y), (y, UNIT)}

    def altered(a, b):
        z = compact(a, b)
        return inv0(z) if (a, b) in edits else z

    _, old = incidence(compact)
    _, new = incidence(altered)
    fixed, changed = resolve(altered, Counter())
    check(not changed, 'diagonal should be unchanged')
    for a, b in product(POINTS, repeat=2):
        check(old(a, b) == new(a, b), 'unexpected incidence change')
        check((fixed(a, b) != compact(a, b)) == ((a, b) in edits), 'mutation')
    for r, reverse in product((E, neg(E)), (True, False)):
        read = output(r, reverse)
        check(any(altered(a, b) != read(a, b) for a, b in
                  ((UNIT, UNIT), (UNIT, y))), 'unnoticed mutation', r, reverse)
    return 'all four readouts rejected the altered table despite unchanged incidence and diagonals'


if __name__ == '__main__':
    print('resolution', len(POINTS), 'points', dict(resolution()))
    print('control', mutation())
