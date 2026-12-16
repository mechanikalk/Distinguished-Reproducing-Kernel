"""Exact point, column and ordered reading checks with no subprocesses."""
from itertools import product
from examples import E, add, sub, mul, star, norm, neg, cube, check


def bits(mask):
    while mask:
        first = mask & -mask
        yield first.bit_length() - 1
        mask ^= first


def read_table(K):
    """Evaluate the point formula directly on a finite function table.

    Integers represent sets of column indices. Directions with identical
    partitions can be merged because the diagram only asks for agreement.
    """
    points = range(len(K))
    constant = {x for x in points if len(set(K[x])) == 1}
    links = [sum(1 << y for y in points if K[x][y] in constant or K[y][x] in constant)
             for x in points]
    blank = sum(1 << i for i in points if not links[i])
    tests = set()
    for i in bits(((1 << len(K))-1) ^ blank):
        ray = sum(1 << w for w in points if i == w or not (links[i] & links[w]))
        columns = tuple(row & ray for row in links)
        tests.add(tuple(sum(1 << b for b in points if columns[a] == columns[b])
                        for a in points))
    languages = {}
    for o in bits(blank):
        mirror = set()
        for i, j, d in product(tests, repeat=3):
            if (i[o] & d[o]) & ~blank:
                continue
            for z in bits(j[o]):
                xs = i[o] & d[z]
                if not xs:
                    continue
                for y in bits(i[o]):
                    if not (i[z] & j[y]) & ~d[o]:
                        mirror.update((x, y) for x in bits(xs))
        e = K[o][o]
        y = K[e][e]
        # The reference reflection j is fixed before the incoming edge.
        replies = set()
        for a in points:
            u, v = K[a][e], K[e][a]
            for b, k in mirror:
                if b == v:
                    replies.add((K[u][v], K[u][k]))
        winners = {j for b, j in mirror if b == y and all(
            (K[K[a][e]][y], K[K[a][e]][j]) in replies for a in points)}
        languages[o] = (mirror, winners)
    return languages


def small_tables():
    passes = []
    for cells in product(range(2), repeat=4):
        table = cells[:2], cells[2:]
        verdict = read_table(table)
        if any(winners for _, winners in verdict.values()):
            passes.append(cells)
        if cells == (1, 1, 1, 0):
            check(verdict == {0: ({(0, 0)}, {0})}, verdict)
    check(passes == [(1, 0, 0, 0), (1, 1, 1, 0)], passes)
    check((0, 0, 0, 0) not in passes and (1, 1, 1, 1) not in passes, passes)
    print('two-point tables passing the column test', passes)


def planes(p):
    """The predicted opposite comes from coordinates only after the
    incidence calculation. No claim of a geometric return over a finite field.
    """
    points = tuple(product(range(p), repeat=2))
    table = tuple(tuple(p * pow(1+a*c+b*d, 3, p) for c, d in points) for a, b in points)
    read = read_table(table)
    check(set(read) == {0}, 'origin', p)
    mirror, winners = read[0]
    expected = {(r, ((-a) % p)*p + ((-b) % p)) for r, (a, b) in enumerate(points)}
    check(mirror == expected, 'reflection', p, mirror ^ expected)
    # A closed path at the unit yields a square of a cube. The reference
    # product is the old output multiplied by the diagonal label 8.
    labels = {pow(u, 3, p) for u in range(p)}
    squares = {u*u % p for u in labels}
    desired = {8*u % p for u in labels}
    check(bool(winners) == (desired <= squares), 'column', p, winners)
    check(not winners, 'negative control', p)
    print('plane mod', p, 'mirrors', len(mirror), 'wrong pairs rejected',
          len(points)**2 - len(mirror), 'missing products', sorted(desired-squares))


def cayley(p):
    """An ordered comparison is q. The input used to choose the new
    scalar is its adjoint. No candidate enters the choice of the scalar.
    """
    pts = tuple(product(range(p), repeat=2))

    def mod(z):
        return z[0] % p, z[1] % p

    phases = {u for u in pts if norm(u) % p == 1}

    def read(q, c):
        return mod(cube(add(E, mul(q, star(c)))))

    base = {q: (read(q, E), read(q, neg(E))) for q in pts}
    swaps = 0
    failures = set()
    for q in pts:
        diff = mod(sub(star(q), q))
        num, den = sub(E, diff), add(E, diff)
        check(norm(den) % p, 'denominator', q)
        c = mod(mul(mul(num, star(den)), (pow(norm(den), -1, p), 0)))
        check(c in phases and mod(mul(c, den)) == mod(num), 'unit', q)
        check((c == mod(star(c))) == (q == mod(star(q))), 'adjoint', q)
        moved = read(q, c), read(q, neg(c))
        for t in pts:
            # Do the two signed measurements first, then the rotated pair.
            if base[t] == base[q] and q != t:
                if t == mod(star(q)):
                    swaps += 1
            passed = base[t] == base[q] and (read(t, c), read(t, neg(c))) == moved
            if passed != (q == t):
                failures.add((q, t))
    # A field with a real square root of -3 violates the hypothesis
    # used in nx_joint. Opposite real roots collide even after this
    # Cayley test. Preserve these as out-of-scope negative controls.
    predicted = {((a, 0), (-a % p, 0)) for a in range(p) if (a*a+3) % p == 0}
    check(failures == predicted, 'unexpected collisions', p, failures ^ predicted)
    for q, t in failures:
        # The earlier nx_norm step needs fixed_cubic on these two norms.
        a, b = norm(add(E, q)) % p, norm(add(E, t)) % p
        check(a != b and pow(a, 3, p) == pow(b, 3, p), 'fixed cubic', p, q, t)
        check(any(read(q, u) != read(t, u) for u in phases), 'all phases fail', p)
    check(len(phases) == p+1, 'phase count', p)
    if p == 11:
        check(swaps == 2, 'wrong number of ambiguous orders', swaps)
    print('extension mod', p, 'ordered tests', len(pts)**2, 'swaps resolved', swaps,
          'out-of-scope collisions', sorted(failures))


if __name__ == '__main__':
    small_tables()
    for prime in (3, 5, 7, 11):
        planes(prime)
    for prime in (7, 11, 19, 23):
        cayley(prime)
