"""Exact small tests of the unscaled contact and two midpoint claims.

No external tools or numerical tolerances. Small relation search includes
all placements by arbitrary total onto relations, including duplicated rows.
"""
from itertools import product, permutations
from fractions import Fraction
from math import isqrt

from examples import O, E, I, add, sub, mul, cube, inverse, star, norm, neg, check

P = range(4)
BIT = (1, 2, 4, 8)


def columns(rows):
    return tuple(sum(BIT[x] for x in P if rows[x] & BIT[y]) for y in P)


def images(mask):
    return tuple(x for x in P if mask & BIT[x])


def frame_search(q):
    """q is symmetric. Return triples admitting a frame, once per e,o,f.

    Every bridge permutes the classes of identical rows. Slides also permute
    those classes because the joint readings along all live directions
    distinguish the rows. Test these permutations using one representative
    per class. All representatives may be restored at once. Paired motions
    only have forward contact preservation, so enumerate them separately.
    """
    if not any(q):
        # No contacts, every row blank, all lines full, every triple works.
        return set(product(P, repeat=3))
    line = tuple(sum(BIT[y] for y in P if q[x] == q[y] or not q[x] & q[y]) for x in P)
    reps = tuple(dict.fromkeys(q.index(r) for r in q))
    quotient = tuple(q.index(r) for r in q)
    onto = []
    bridges = []
    perpendicular = []
    for perm in permutations(reps):
        d = dict(zip(reps, perm))
        image = tuple(d[quotient[x]] for x in P)
        if all(bool(q[x] & BIT[y]) == bool(q[image[x]] & BIT[image[y]])
               for x, y in product(reps, repeat=2)):
            bridges.append(image)
            if all(not q[image[x]] & line[x] for x in reps):
                perpendicular.append(image)
        if all((q[x] & line[k] == q[y] & line[k]) ==
               (q[image[x]] & line[k] == q[image[y]] & line[k])
               for k, x, y in product(reps, repeat=3) if q[k]):
            onto.append(image)
    if not perpendicular:
        return set()

    # Every H must stay within blocks of equal line membership. For
    # fixed H the maximal possible G contains every admissible second
    # leg. It is feasible precisely when total and onto. Every smaller
    # choice of G has its placements inside this one.
    blocks = tuple(sum(BIT[y] for y in P if line[x] == line[y]) for x in P)
    options = [tuple(mask for mask in range(1, 16) if mask & block == mask)
               for block in blocks]
    carries = set()
    for h in product(*options):
        if h[0] | h[1] | h[2] | h[3] != 15:
            continue
        g = tuple(sum(BIT[v] for v in images(blocks[y])
                      if all(h[x] & q[v] == h[x] for x in images(q[y]))) for y in P)
        if not all(g) or g[0] | g[1] | g[2] | g[3] != 15:
            continue
        for x, y in product(P, repeat=2):
            for u, v in product(images(h[x]), images(g[y])):
                carries.add((x, y, u, v))

    result = set()
    for e in P:
        if any(not any((e, v, u, e) in carries and (u, v, a, e) in carries
                       for u, v in product(P, repeat=2))
               for a in images(line[e]) if q[a]):
            continue
        if any(not any(line[e] & BIT[bridge[x]] for bridge in bridges)
               for x in images(q[e])):
            continue
        for f in P:
            if not any(p[f] == quotient[e] for p in perpendicular):
                continue
            if not all(q[x] & line[f] or line[e] & BIT[x] for x in P):
                continue
            if not any(n[q.index(0)] == quotient[e] and
                       all(q[x] & line[f] == q[n[x]] & line[f] for x in reps) for n in onto):
                continue
            for o in P:
                if q[o] == 0:
                    result.add((e, o, f))

    for e, o, f in result:
        axial = bool(q[e] & line[e])
        any_contact = any(q[x] & line[x] for x in P)
        separated = not line[e] & BIT[f]
        check(axial == any_contact == separated, q, e, o, f)
    return result


def triangle():
    q = (0, 12, 10, 6)
    frames = frame_search(q)
    check((1, 0, 1) in frames)
    check(all(not q[x] & BIT[x] for x in P))
    # The explicit slide in the draft exchanges 0 with 1 and 2 with 3.
    for x, k in product(P, repeat=2):
        old = bool(q[x] & BIT[k])
        new = bool(q[x ^ 1] & BIT[k])
        check(new == (old ^ bool(k & 2)))
    for x in (2, 3):
        perm = (0, 2, 1, 3) if x == 2 else (0, 3, 2, 1)
        check(perm[x] == 1)
        check(all(bool(q[i] & BIT[j]) == bool(q[perm[i]] & BIT[perm[j]])
                  for i, j in product(P, repeat=2)))
    return q


def exhaustive():
    expected = triangle()
    eligible = duplicates = nonempty = triples = 0
    for mask in range(1 << 16):
        q = tuple((mask >> (4 * x)) & 15 for x in P)
        if 0 not in q or q != columns(q):
            continue
        eligible += 1
        duplicates += len(set(q)) < 4
        frames = frame_search(q)
        if frames and any(q):
            nonempty += 1
            triples += len(frames)
            blank = q.index(0)
            check(all(r == 0 if x == blank else r == 15 - BIT[blank] - BIT[x]
                      for x, r in enumerate(q)), q)
            check(frames == {(e, blank, e) for e in P if e != blank}, q, frames)
            if blank == 0:
                check(q == expected)
    check(nonempty == 4 and triples == 12)
    print(f'65536 four-point tables, {eligible} symmetric with a blank row '
          f'({duplicates} with duplicates), {nonempty} nonempty tables with '
          f'{triples} admitted triples, all triangles with one blank row')


def scale(a, x):
    return tuple(mul(a, v) for v in x)


def h(x, y):
    return add(mul(x[0], star(y[0])), mul(x[1], star(y[1])))


def coordinates(i, x):
    j = (neg(star(i[1])), star(i[0]))
    return h(x, i), h(x, j)


def readings(i, x, y):
    d = h(coordinates(i, x), coordinates(i, y))
    check(d == h(x, y))
    return scale(cube(add(E, d)), i), scale(inverse(cube(sub(E, d))), i)


def signed_tests():
    # Several different initial lengths and axes, including mixed phase.
    origins = ((3, 0), (0, 4)), ((1, 1), (1, -1)), ((2, 0), O), (O, (3, 4))
    zero = (O, O)
    counts = contacts = placements = poles = zeros = 0
    for e in origins:
        n = sum(norm(r) for r in e)
        length = isqrt(n)
        check(length * length == n and n != 1)
        for sign in (1, -1):
            target = scale((Fraction(sign, n), 0), e)
            check(h(target, e) == (sign, 0))
            check(h(e, e) not in (E, neg(E)))
            a = mul(E if sign == 1 else I, (Fraction(1, length), 0))
            pool = {E, neg(E), I, neg(I), a, neg(a), (2, 1), (1, -3),
                    (Fraction(1, length), 0), (0, Fraction(1, length))}
            # Add the unique second multiplier for each first one.
            # Without the common column every sampled first leg now works.
            pool |= {mul((Fraction(sign, n), 0), inverse(c)) for c in pool}
            mid = set()
            independent = set()
            for c, d in product(pool, repeat=2):
                u = scale(c, e)
                v = scale(star(c), e)
                check(scale(inverse(star(c)), v) == e)
                if scale(d, u) == target:
                    independent.add(u)
                    if scale(inverse(star(d)), v) == e:
                        mid.add(u)
            i, j = scale(a, e), scale(neg(a), e)
            check(independent == {scale(c, e) for c in pool} and mid < independent)
            check(mid == {i, j} and i != j and j == scale(neg(E), i))
            check(h(i, i) == h(j, j) == E)
            counts += len(mid)
            contacts += 1
            points = (e, target, zero, i, j, (E, O), (I, E), (O, E))
            for x, y in product(points, repeat=2):
                k, l = readings(i, x, y)
                other_k, other_l = readings(j, x, y)
                check(other_k == scale(neg(E), k) and other_l == scale(neg(E), l))
                check((k == zero) == (h(x, y) == neg(E)))
                check((l == zero) == (h(x, y) == E))
                if x == zero or y == zero:
                    check(k == i == l and other_k == j == other_l)
                zeros += k == zero
                poles += l == zero
                placements += 1
    check(zeros and poles)
    print(f'{contacts} unscaled contact targets, {counts} signed middle rows, '
          f'{placements} paired outputs, including {zeros} compact zeros and {poles} poles')


if __name__ == '__main__':
    exhaustive()
    signed_tests()
