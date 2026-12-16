"""Independent finite checks for coupled and incompatible path closures."""
from itertools import product
from collections import defaultdict
from examples import O, E, add, sub, star, mul, norm, cube, neg, check


def run(p):
    # Gaussian pairs over F_p. The involution preserves the quadratic form.
    field = list(product(range(p), repeat=2))

    def mod(a):
        return a[0] % p, a[1] % p

    def opposite(a):
        return mod(neg(a))

    def inv(a):
        if a == O:
            return O
        return mod(mul(star(a), (pow(norm(a), -1, p), 0)))

    def pairing(a, b):
        return mod(mul(a, star(b)))

    def compact(a, b):
        return mod(cube(add(E, pairing(a, b))))

    def partner(a, b):
        return inv(mod(cube(sub(E, pairing(a, b)))))

    def read(table, a, c):
        return pairing(table(a, E), table(E, c))

    def signs(table, a, c):
        x, y = table(a, E), table(E, c)
        return table(x, y), table(x, opposite(y))

    # Generate all replies directly, independently of the root argument.
    roots = {mod(mul(t, t)) for t in field}
    left, right = defaultdict(set), defaultdict(set)
    for d in field:
        left[read(compact, d, d)].add(d)
        right[read(partner, d, d)].add(d)

    phases = [t for t in field if norm(t) % p == 1]
    check(len(phases) == p + 1)
    # For a given pairing value, directly check a representative path at
    # all phase multipliers in both final tables. No large table is built.
    seen = set()
    closed = poles = 0
    for a, c in product(field, repeat=2):
        i, j = opposite(a), opposite(c)
        q, r = read(compact, a, c), read(partner, i, j)
        check(r == inv(q), p, a, c)
        check({opposite(d) for d in left[q]} == right[r], p, a, c, q, r)
        base = mod(mul(add(E, a), add(E, c)))
        check(bool(left[q]) == (base in roots), p, a, c, q)
        if not left[q]:
            continue
        closed += 1
        poles += q == O
        if q in seen:
            continue
        seen.add(q)
        for d in left[q]:
            h = opposite(d)
            for source, x, y, b in ((compact, a, c, d), (partner, i, j, h)):
                u, v = source(b, E), source(E, b)
                for phase in phases:
                    for final in (compact, partner):
                        check(final(source(x, E), mod(mul(phase, source(E, y)))) ==
                              final(u, mod(mul(phase, v))), p, phase, a, c, b)
    size = p*p
    check(closed == 2*size-1+(size-1)**2//2 and poles == 2*size-1)
    # At the opposite of the unit the opening point is unchanged
    # between the two column questions. Search independently over d.
    n = opposite(E)
    replies = []
    for table in (compact, partner):
        target = signs(table, n, E)
        replies.append({d for d in field if signs(table, d, d) == target})
    check(replies == [{n}, {E}], p, replies)
    print(f"mod {p}: {closed}/{size**2} paired paths close, {poles} zero products, "
          f"{len(phases)} phases, disjoint replies -1 and +1")


def mirrors():
    # In a 3 by 3 plane give every point two distinct names. The ray
    # disjunction compares names at its anchor, never their projections.
    points = list(product(range(3), repeat=2))
    names = range(2*len(points))

    def point(a):
        return points[a//2]

    def dot(a, b):
        (x, y), (u, v) = point(a), point(b)
        return (x*u+y*v) % 3

    def name(x, y):
        return 2*points.index((x % 3, y % 3))

    o, e, f, d = name(0, 0), name(1, 0), name(0, 1), name(1, 1)
    hits = 0
    for level in (1, 2):
        links = [{b for b in names if dot(a, b) == level} for a in names]
        ray = [{b for b in names if a == b or links[a].isdisjoint(links[b])} for a in names]

        def agree(i, a, b):
            return links[a] & ray[i] == links[b] & ray[i]

        for i, j, k in product((f, f+1), (e, e+1), (d, d+1)):
            check(links[i] and links[j] and links[k])
            check(all(not links[w] for w in names if agree(i, o, w) and agree(k, o, w)))
            for x, y in product(names, repeat=2):
                if point(x)[1]:
                    continue
                mirror = (agree(i, o, x) and agree(i, o, y) and
                          any(agree(j, o, z) and agree(k, x, z) and
                              all(agree(k, o, t) for t in names if agree(i, z, t) and agree(j, y, t))
                              for z in names))
                check(mirror == (point(y) == ((-point(x)[0]) % 3, 0)))
                hits += 1
    print(hits, "mirror checks with duplicated names on both contact relations")


if __name__ == '__main__':
    mirrors()
    for p in (7, 11):
        run(p)
