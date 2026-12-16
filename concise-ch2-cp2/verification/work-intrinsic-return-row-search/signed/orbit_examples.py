"""Small independent checks of shared placements, labels and crossing paths.

The field calculations test the scalar formulas. The permutation calculation
tests the crossing argument alone. Neither is a model of the full geometry.
"""
from itertools import permutations, product

from examples import O, E, I, add, sub, star, mul, norm, cube, neg, check


def scalar_test(p):
    field = tuple(product(range(p), repeat=2))
    live = field[1:]

    def mod(a):
        return a[0] % p, a[1] % p

    def times(a, b):
        return mod(mul(a, b))

    def inv(a):
        if a == O:
            return O
        return times(star(a), (pow(norm(a), -1, p), 0))

    def pairing(x, y):
        return times(x, star(y))

    def labels(t):
        return mod(cube(add(E, t))), inv(mod(cube(sub(E, t))))

    # Test the positive implication first on the contact (1,-1).
    # Verify its surviving candidates on all entries in both orders.
    opposite = mod(neg(E))
    partner = {}
    column = {}
    for h in live:
        choices = [g for g in live if pairing(h, times(g, opposite)) == opposite]
        check(choices == [mod(star(inv(h)))], p, h, choices)
        g = partner[h] = choices[0]
        (column[h],) = (v for v in field if times(g, v) == E)
    check(partner[I] == I and times(I, I) == opposite)

    # Keep only the possible labels for one pairing value. No large table.
    readings = {t: (labels(t), labels(mod(star(t)))) for t in field}
    entries = 0
    for h, g in partner.items():
        for x in field:
            hx = times(h, x)
            for y in field:
                gy = times(g, y)
                before = pairing(x, y)
                after = pairing(hx, gy)
                check((before != opposite or after == opposite) and
                      readings[before] == readings[after], p, h, x, y)
                entries += 1

    free, shared = set(), set()
    matched = 0
    for h, k in product(live, repeat=2):
        # H(1) = h. Both second legs must send the very same v to 1.
        a = times(k, h)
        free.add(a)
        if times(partner[k], column[h]) == E:
            check(h == k, p, h, k)
            matched += 1
            shared.add(a)
    squares = {times(t, t) for t in live}
    check(matched == len(live) and free == set(live))
    check(shared == squares and len(shared) * 2 == len(live))
    check(opposite in shared)
    print(f'F_{p}^2: {len(free)} unrestricted and {len(shared)} shared targets, '
          f'{entries} ordered placements on two faces')


def crossing_test():
    # S3 x C2 acts on three positions with a side bit. The partner exchanges
    # two positions by conjugation. Crossings preserve the side in both senses.
    points = tuple(product(range(3), range(2)))
    group = tuple(product(permutations(range(3)), range(2)))
    swap = (1, 0, 2)

    def act(g, x):
        return g[0][x[0]], g[1] ^ x[1]

    def partner(g):
        return tuple(swap[g[0][swap[i]]] for i in range(3)), g[1]

    def back(g, x):
        return g[0].index(x[0]), g[1] ^ x[1]

    for g, x in product(group, points):
        z = act(g, x)
        check(act(partner(g), z)[1] == back(partner(g), z)[1] == x[1])
    count = shared = different = noncommuting = 0
    for h, a, e in product(group, group, points):
        u, v = act(h, e), back(partner(h), e)
        x, y = act(a, u), act(partner(a), v)
        middle = act(a, back(h, e))

        def turn(t):
            return act(a, act(h, back(a, t)))

        check(turn(turn(middle)) == x and y[1] == middle[1] == x[1])
        count += 1
        noncommuting += x != act(h, act(a, e))
        if y == e:
            shared += 1
            different += x != act(h, u)
    check(different and noncommuting)
    print(f'Crossings: {count} cases, {noncommuting} order changes, {shared} shared, '
          f'{different} shared cases where repeating the first action fails')


if __name__ == '__main__':
    for prime in (7, 11):
        scalar_test(prime)
    crossing_test()
