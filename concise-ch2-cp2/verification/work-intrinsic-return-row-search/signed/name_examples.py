"""Finite checks of signed cubic probes and naming. No claim of a full return."""
from itertools import product
from examples import O, E, add, sub, mul, star, norm, cube, check


def run(p):
    # Work in the field of pairs modulo p, with i^2 = -1.
    scalars = tuple(product(range(p), repeat=2))

    def mod(a):
        return a[0] % p, a[1] % p

    def inverse(a):
        if a == O:
            return O
        return mod(mul(star(a), (pow(norm(a), -1, p), 0)))

    def compact(a):
        return mod(cube(add(E, a)))

    def probe(a):
        return tuple(compact(mul((j, 0), star(a))) for j in (1, -1, 2, -2))

    def contact(a):
        # Unique scalar t for which 1 + t * conjugate(a) vanishes.
        if a == O:
            return None
        return mod(sub(O, inverse(star(a))))

    # The second face at a probe is the reciprocal of the opposite
    # compact reading, even when that reading vanishes.
    short, full, cuts = {}, {}, {}
    for a in scalars:
        v = probe(a)
        short.setdefault(v[:2], []).append(a)
        check(v not in full, p, a, v)
        full[v] = a
        for j, index in ((1, 1), (2, 3)):
            b = mod(sub(E, mul((j, 0), star(a))))
            check(inverse(v[index]) == mod(cube(inverse(b))), p, j, a)
        t = contact(a)
        check(t not in cuts and (t is None or compact(mul(t, star(a))) == O), a)
        cuts[t] = a
    twins = ((0, 5), (0, 6))
    if p == 11:
        check(twins[0] != twins[1] and probe(twins[0])[:2] == probe(twins[1])[:2])
    size = len(scalars)
    check(len(full) == len(cuts) == size)
    print(f"mod {p}: {size} scalars, {len(short)} signed pairs, {len(full)} four-entry codes")
    if p != 11:
        return

    def entry(x, y):
        return compact(add(mul(x[0], star(y[0])), mul(x[1], star(y[1]))))

    probes = tuple((a, O) if i == 0 else (O, a)
                   for i in (0, 1) for a in ((1, 0), (-1, 0), (2, 0), (-2, 0)))

    # Decode the plane one point at a time. No quadratic table is stored.
    count = 0
    for x in product(scalars, repeat=2):
        values = tuple(entry(v, x) for v in probes)
        check((full[values[:4]], full[values[4:]]) == x)
        check(tuple(cuts[contact(a)] for a in x) == x)
        count += 1
    check(count == size * size)

    # Pull back every role of the ternary comparison, including the output.
    # The new name None denotes f. No output lies over f.
    o, e, f = (O, O), (E, O), (O, E)

    def read(x):
        return f if x is None else x

    def labels(x, y, alias):
        z = (entry(read(x), read(y)), O)
        return (z, None) if z == alias else (z,)

    check(all(len(labels((a, O), e, f)) == 1 for a in scalars))
    for x in product(scalars, repeat=2):
        check(labels(x, f, f) == labels(x, None, f))
        check(labels(f, x, f) == labels(None, x, f))
    check(len(labels(o, o, e)) == 2)  # Duplicating the unit is detectable.
    print(f"{count} plane points decoded, transverse duplicate invisible, unit duplicate visible")


if __name__ == "__main__":
    for prime in (7, 11, 23, 47):
        run(prime)
