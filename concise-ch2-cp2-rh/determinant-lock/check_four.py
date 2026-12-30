"""Independent enumeration over F2[t]/(t^2+t+1), using orthonormal columns."""
from collections import Counter
from functools import reduce
from itertools import permutations, product
from operator import xor


def mul(x, y):
    # The low bit is the constant coefficient. Replace t^2 by t+1.
    p = (x if y & 1 else 0) ^ (x << 1 if y & 2 else 0)
    return p ^ 7 if p & 4 else p


def inner(x, y):
    return reduce(xor, (mul(a, mul(b, b)) for a, b in zip(x, y)), 0)


def det(cols):
    # Both signs coincide in characteristic two.
    return reduce(xor, (reduce(mul, (col[i] for i, col in zip(p, cols)), 1)
                        for p in permutations(range(len(cols)))), 0)


def unitary(n):
    unit = [v for v in product(range(4), repeat=n) if inner(v, v) == 1]

    def extend(cols):
        if len(cols) == n:
            yield cols
            return
        for v in unit:
            if all(inner(v, w) == 0 for w in cols):
                yield from extend(cols + (v,))

    return {a: det(a) for a in extend(())}


def scale(z, a):
    return tuple(tuple(mul(z, x) for x in col) for col in a)


def diag(z, n):
    return tuple(tuple((z if i == 0 else 1) if i == j else 0 for i in range(n))
                 for j in range(n))


def check():
    u, v = unitary(3), unitary(2)
    su, sv = [a for a in u if u[a] == 1], [b for b in v if v[b] == 1]
    assert (len(u), len(v), len(su), len(sv)) == (648, 18, 216, 6)
    locked = {(a, b) for a, b in product(u, v) if u[a] == v[b]}
    identity = (diag(1, 3), diag(1, 2))
    phases = [z for z in range(4) if mul(z, mul(z, z)) == 1]
    images, kernel = Counter(), set()
    for a, b, z in product(su, sv, phases):
        pair = (scale(mul(z, z), a), scale(mul(z, mul(z, z)), b))
        images[pair] += 1
        if pair == identity:
            kernel.add((a, b, z))
    assert kernel == {(scale(z, identity[0]), identity[1], z) for z in (1, 2, 3)}
    assert set(images) == set(product(su, sv)) <= locked
    assert (len(locked), sum(images.values()), len(images), set(images.values())) == (3888, 3888, 1296, {3})
    assert (diag(2, 3), diag(2, 2)) in locked - images.keys()
    print("Checked 3888 triples, 3888 locked pairs, 1296 images with three lifts each.")


if __name__ == "__main__":
    check()
