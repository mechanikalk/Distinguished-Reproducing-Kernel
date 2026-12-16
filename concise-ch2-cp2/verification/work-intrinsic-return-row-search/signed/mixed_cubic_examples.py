"""Finite check of simultaneous scalar laws, using exact Gaussian fractions."""
from examples import E, I, O, add, check, cube, inverse, mul, neg, norm, star, sub
from center_examples import pairing, reading
from converse_examples import dual, read_group, sample
from length_examples import attainable, projected_input, run


def mixed(a):
    return mul(a, mul(star(a), star(a)))


def value(x, y, direct):
    h = pairing(x, y)
    return mixed(add(E, h)) if direct else inverse(mixed(sub(E, h)))


def compare(points, direct):
    standard = [[reading(x, y, direct) for y in points] for x in points]
    other = [[value(x, y, direct) for y in points] for x in points]
    actions = read_group(other)
    check(actions == read_group(standard), 'point actions')
    def projection(table):
        return projected_input(points, [[frozenset((z,)) for z in row] for row in table])
    old = projection(standard)
    check(old is not None and projection(other) == old, 'contacts and unit')
    out, back = {}, {}
    changed = 0
    for i, row in enumerate(standard):
        for j, z in enumerate(row):
            w = other[i][j]
            check(out.setdefault(z, w) == w and back.setdefault(w, z) == z, 'equality of cells')
            check(norm(z) == norm(w) and star(w) == other[j][i], 'modulus and adjoint')
            if i == j:
                check(w == z, 'diagonal')
            changed += z != w
    check(changed, 'unchanged on all pairs')
    print('compact' if direct else 'partner', changed, 'changed cells,',
          len(out), 'distinct labels,', len(actions[0]), 'actions')
    return other, actions[2]


def trials():
    points = sample()
    compact, half = compare(points, True)
    partner, opposite = compare(points, False)
    check(half == opposite and dual(compact, half) == partner and dual(partner, half) == compact,
          'coordinate round trips')
    shifts = {add(E, pairing(x, y)) for x in points for y in points}
    depth = len(attainable(points, neg(E))) - 1
    def agrees(a, f):
        return 2*f(a)[0] == run(2*a[0], norm(a), depth)
    def reversed_order(a):
        return star(cube(a))
    missed = changed = reversed_failures = 0
    for a in shifts:
        z = mixed(a)
        check(mixed(star(a)) == star(z) and mixed(inverse(a)) == inverse(z), 'adjoint and inverse')
        check(mixed(mul(I, a)) == mul(neg(I), z), 'turn')
        for b in shifts:
            check(mixed(mul(a, b)) == mul(z, mixed(b)), 'product')
        rotated = mul(I, a)
        check(agrees(a, reversed_order) and agrees(rotated, reversed_order), 'unturned trace')
        reversed_failures += reversed_order(rotated) != mul(neg(I), reversed_order(a))
        check(agrees(a, cube) and agrees(rotated, cube), 'reference trace')
        check((agrees(a, mixed) and agrees(rotated, mixed)) == (cube(a) == z), 'joint test')
        changed += z != cube(a)
        missed += z != cube(a) and agrees(a, mixed)
    a = add(E, I)
    check(cube(a) == (-2, 2) and mixed(a) == (2, -2) and not agrees(a, mixed), 'witness')
    check(reversed_failures, 'turn should detect opposite orientation')
    print(reversed_failures, 'turn failures under reversal, all scalar traces unchanged')
    print(len(shifts), 'shifts,', len(shifts)**2, 'products,', changed,
          'altered readings,', missed, 'missed by the first trace alone')


if __name__ == '__main__':
    trials()
