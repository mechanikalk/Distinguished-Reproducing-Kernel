"""Small incidence searches and exact checks of the pointwise slide formula."""
from itertools import combinations_with_replacement, permutations, product
from examples import E, I, O, add, check, inverse, mul, neg, star, sub
from ray_examples import h, scale

P = range(5)
BIT = tuple(1 << x for x in P)
FULL = sum(BIT)


def members(mask):
    return (i for i in P if BIT[i] & mask)


def paired(q, lines):
    """Enumerate total onto H within membership blocks. Compute maximal G.

    Any smaller admissible G extends to this one without losing a placement.
    Use names throughout, including when multiple points have the same row.
    """
    blocks = [sum(BIT[y] for y in P if lines[x] == lines[y]) for x in P]
    choices = [tuple(i for i in range(1, FULL+1) if i & mask == i) for mask in blocks]
    carries = set()
    for left in product(*choices):
        if left[0] | left[1] | left[2] | left[3] | left[4] != FULL:
            continue
        right = [sum(BIT[v] for v in members(blocks[y])
                     if all(left[x] & q[v] == left[x] for x in members(q[y]))) for y in P]
        if not all(right) or right[0] | right[1] | right[2] | right[3] | right[4] != FULL:
            continue
        for x, y in product(P, repeat=2):
            for u, v in product(members(left[x]), members(right[y])):
                carries.add((x, y, u, v))
    return carries


def site_tests(q):
    """Find sites with prescribed blank 0. Test existence independently.

    A total onto forward motion descends to a surjection of row classes.
    Indeed, agreeing along every live ray implies identical rows. In a
    finite table this surjection permutes the classes. Test the forward
    implication alone before examining the reverse. The paired motions
    are enumerated separately, without a permutation restriction.
    """
    reps = tuple(dict.fromkeys(q.index(row) for row in q))
    if len(reps) < 3:
        return
    rep = tuple(q.index(row) for row in q)
    live = [i for i in P if q[i]]
    lines = tuple(sum(BIT[y] for y in P if q[x] == q[y] or not q[x] & q[y]) for x in P)
    rays = tuple(sum(BIT[y] for y in P if x == y or not q[x] & q[y]) for x in P)

    def same(k, x, y):
        return not (q[x] ^ q[y]) & rays[k]

    for k, x, y in product(P, repeat=3):
        check(same(k, x, y) == (not (q[x] ^ q[y]) & lines[k]))

    bridges, perpendicular, forward = [], [], []
    for perm in permutations(reps):
        image = dict(zip(reps, perm))
        p = tuple(image[r] for r in rep)
        if all(bool(q[x] & BIT[y]) == bool(q[p[x]] & BIT[p[y]]) for x,y in product(reps, repeat=2)):
            bridges.append(p)
            if all(not q[p[x]] & lines[x] for x in P):
                perpendicular.append(p)
        if all(not same(k, x, y) or same(k, p[x], p[y])
               for k in live for x,y in product(reps, repeat=2)):
            forward.append(p)
    if not perpendicular:
        return
    carries = None
    for e, f in product(live, repeat=2):
        if lines[e] & BIT[f] or not any(p[f] == rep[e] for p in perpendicular):
            continue
        if not all(q[x] & rays[f] or lines[e] & BIT[x] for x in P):
            continue
        if not all(any(lines[e] & BIT[p[x]] for p in bridges) for x in members(q[e])):
            continue
        if carries is None:
            carries = paired(q, lines)
        if not all(any((e,v,u,e) in carries and (u,v,a,e) in carries
                       for u,v in product(P, repeat=2)) for a in members(lines[e]) if q[a]):
            continue
        corners = [[y for y in P if same(f,x,y) and
                    all(not same(k,0,x) or same(k,e,y) for k in live)] for x in P]
        tests = [(a,b) for a in P if not lines[e] & BIT[a] for b in corners[a]]
        point = [[y for y in corners[x] if all(not same(k,x,a) or same(k,y,b)
                                               for a,b in tests for k in live)] for x in P]
        moves = [p for p in forward if q[p[0]]]
        slides = [p for p in forward if p[0] == rep[e] and all(same(f,x,p[x]) for x in P)]
        check(e in point[0] and all(point) == bool(moves) == bool(slides), q, e, f)
        if all(point):
            check(set().union(*point) == set(P))
            check(all({rep[y] for y in point[x]} == {p[x]} for x in P for p in slides))
        yield e, f, corners, point


def finite():
    # Four live points with just the opposite point missing from each row.
    example = (0, 26, 28, 14, 22)
    e, f, corners, point = next(item for item in site_tests(example) if item[:2] == (1,2))
    check(all(corners) and corners[f] == [3,4] and not point[f])
    print('Five-point example, candidates at f:', corners[f], 'compatible:', point[f])
    # Symmetry and the blank force all but ten entries.
    cells = tuple(combinations_with_replacement(range(1,5), 2))
    count = sites = weak = total = repeated = 0
    for mask in range(1 << len(cells)):
        q = [0]*5
        for i,(x,y) in enumerate(cells):
            if mask & (1 << i):
                q[x] |= BIT[y]
                q[y] |= BIT[x]
        trials = list(site_tests(tuple(q)))
        count += bool(trials)
        sites += len(trials)
        repeated += bool(trials) and len(set(q)) < 5
        for _,_,corners,point in trials:
            weak += all(corners)
            total += all(point)
    check(count and sites and weak > total)
    print(f'1024 symmetric tables with blank 0, {count} with sites ({repeated} with duplicate rows), '
          f'{sites} choices of axes, {weak} with all corners, {total} with compatible answers')


def plus(x,y):
    return tuple(add(a,b) for a,b in zip(x,y))


def minus(x,y):
    return tuple(sub(a,b) for a,b in zip(x,y))


def perp(x):
    return neg(star(x[1])), star(x[0])


def plane():
    """Check the formula on Gaussian rational samples of the plane.

    In the full plane equality along k means equal Hermitian readings.
    A nonzero difference has a unique perpendicular line. For an off-axis
    input its perpendicular and f determine a unique candidate. For an
    axial input use the off-axis anchor x+f. Check each rejection with an
    explicit contact witness rather than a failed search for a match.
    """
    zero = (O,O)
    points = tuple(product((O,E,I,neg(E),neg(I),(1,-1)), repeat=2))
    accepted = rejected = anchored = 0
    for e in ((E,O),((1,1),(1,-1)),((3,0),(0,4)),(O,(1,-2))):
        f = perp(e)
        check(h(e,f) == O)
        for x in points:
            correct = plus(x,e)
            check(minus(correct,e) == x)
            a = plus(x,f) if h(x,f) == O else x
            ka = perp(a)
            check(h(a,f) != O and h(a,ka) == O and h(e,ka) != O)
            b = plus(a,e)
            check(h(a,f) == h(b,f) and h(b,ka) == h(e,ka))
            for y in set(points) | {correct, x, minus(x,e)}:
                # For axial inputs compare also with the corner at x+f.
                conditions = [(f,x,y)]
                if x != zero:
                    conditions.append((perp(x),e,y))
                if x != a:
                    check(h(e,x) == h(e,a))
                    conditions.append((e,b,y))
                miss = next(((k,u,v) for k,u,v in conditions if h(u,k) != h(v,k)),None)
                check((miss is None) == (y == correct), e, x, y)
                if miss is None:
                    accepted += 1
                    # Equal readings of all sampled pairs must return in both orders.
                    for z in points:
                        k = perp(minus(x,z))
                        if k != zero:
                            check(h(x,k) == h(z,k) and h(y,k) == h(plus(z,e),k))
                    continue
                rejected += 1
                k,u,v = miss
                anchored += (x != a and k == e and u == b)
                # A scalar multiple of k contacts exactly one of u,v under each sign.
                reading = h(u,k) if h(u,k) != O else h(v,k)
                for sign in (E,neg(E)):
                    t = scale(star(mul(sign,inverse(reading))), k)
                    check((h(u,t) == sign) != (h(v,t) == sign))
    check(accepted == 4 * len(points) and rejected and anchored)
    print(f'Gaussian samples, {accepted} accepted, {rejected} other outputs distinguished '
          f'on both signs, {anchored} via an off-axis anchor')


if __name__ == '__main__':
    finite()
    plane()
