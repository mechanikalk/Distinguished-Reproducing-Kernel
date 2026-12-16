"""Small exact tests of the frame calculation. No Lean or Lake invocation."""
from itertools import product

from center_examples import pairing
from converse_examples import UNIT, sample
from examples import E, I, O, add, check, inverse, mul, neg, norm, scale, star, sub


def turn(x):
    return star(x[1]), neg(star(x[0]))


def finite():
    # Entire plane over F_3[i]. This tests the deductions before the
    # square-root and rotation assumptions. Isotropic lines exist here.
    field = list(product(range(3), repeat=2))
    units = field[1:]
    pts = list(product(field, repeat=2))
    ids = range(len(pts))
    index = {x: i for i, x in enumerate(pts)}

    def mod(x):
        return x[0] % 3, x[1] % 3

    def name(x):
        return index[tuple(map(mod, x))]

    def inv(a):
        return next(b for b in units if mod(mul(a, b)) == E)

    def unique_contact(rows, x, y):
        # Common contacts make different rows nonaligned.
        return rows[x] == rows[y] or rows[x].isdisjoint(rows[y])

    o, e, f = map(name, [(O, O), UNIT, (O, E)])
    rot = [name(turn(x)) for x in pts]
    slide = [name((add(x, E), y)) for x, y in pts]
    n = slide.index(o)
    check(slide[o] == e and rot[f] == e and rot[n] == f, 'frame')
    scales = {a: [name(scale(a, x)) for x in pts] for a in units}
    p = scales[I]
    check(p[e] != p.index(e), 'phase must separate rows')
    check(len({mod(mul(a, a)) for a in units}) == 4, 'square obstruction')
    balances = paths = comparisons = 0
    for level in (E, mod(neg(E))):
        rows = [frozenset(j for j in ids if mod(pairing(x, pts[j])) == level) for x in pts]
        check(len(set(rows)) == len(pts), 'row separation')
        lines = [frozenset(j for j in ids if unique_contact(rows, i, j)) for i in ids]
        for i in ids:
            check(all(rot[i] not in rows[j] for j in lines[i]), 'perpendicular')
            check(rows[i] & lines[f] == rows[slide[i]] & lines[f], 'along')
            check(rows[i] & lines[f] or i in lines[e], 'transverse split')
            check({rot[j] for j in rows[i]} == rows[rot[i]], 'edge')
        for k in ids:
            if not rows[k]:
                continue
            # Equality of the entire restricted row is the comparison test.
            images, preimages = {}, {}
            for x in ids:
                a, b = rows[x] & lines[k], rows[slide[x]] & lines[k]
                check(images.setdefault(a, b) == b and preimages.setdefault(b, a) == a,
                      'parallel comparison')
                comparisons += 1
        for alpha, h in scales.items():
            g = scales[inv(mod(star(alpha)))]
            for x in ids:
                check({g[y] for y in rows[x]} == rows[h[x]], 'paired contacts')
                check((rot[x] in rows[h[e]]) == (rot[n] in rows[h[x]]), 'two ends')
                for y in ids:
                    check((rot[y] in rows[h[x]]) == (rot[h[y]] in rows[x]), 'move across')
                    balances += 1
            for m in scales.values():
                check(all(rows[h[m[x]]] == rows[m[h[x]]] for x in ids), 'order')
            # Test both the original motion and its square. P is fixed.
            for a, b in ((h, g), ([h[h[x]] for x in ids], [g[g[x]] for x in ids])):
                dest = a[e]
                u = b.index(e)
                v = p[u]
                d = b.index(dest)
                z = a[v]
                check(b[u] == e and p[u] == v and a[v] == z and b[d] == dest and p[d] == z,
                      'cyclic path')
                paths += 1
        # Both levels have a unique axial contact. The return shift
        # changes sign between the two levels.
        k, = rows[e] & lines[e]
        m = [slide[x] for x in scales[mod(neg(level))]]
        check(m[o] == e and m[k] == o, 'old shift')
        for x, u in enumerate(m):
            check(bool(rows[u] & lines[e]) == (e not in rows[x]), 'return split')
            if not rows[u] & lines[e] and not rows[u] & lines[f]:
                check(x in lines[e], 'axial preimage')
    print('F9', comparisons, 'restricted row comparisons,', balances, 'balances,',
          paths, 'closed paths. Only four of eight nonzero scalars are squares.')


def root_controls():
    # Isolate the corner of the root argument. In both systems -1 has
    # two square roots. Test both contact signs with each root.
    for modulus in (3, 5):
        complex_case = modulus == 3
        field = list(product(range(modulus), range(modulus) if complex_case else (0,)))
        pts = list(product(field, repeat=2))

        def reduce_pair(z):
            return z[0] % modulus, z[1] % modulus

        def times(a, x):
            return tuple(map(reduce_pair, scale(a, x)))

        def r(x):
            return tuple(map(reduce_pair, turn(x)))

        def row(x, level):
            return frozenset(y for y in pts if reduce_pair(pairing(x, y)) == level)

        def aligned(u, v):
            return reduce_pair(sub(mul(u[0], v[1]), mul(u[1], v[0]))) == O

        e, f = UNIT, (O, E)
        roots = [i for i in field if times(i, times(i, e)) == r(r(e))]
        check(len(roots) == 2, 'roots of the motion square')
        results = []
        for level in (E, reduce_pair(neg(E))):
            rows = {x: row(x, level) for x in pts}
            for i in roots:
                partner = next(j for j in field if reduce_pair(mul(i, star(j))) == E)
                j = next(t for t in field if reduce_pair(mul(partner, t)) == E)
                separated = rows[times(i, e)] != rows[times(j, e)]
                x = (E, i)  # Translate i*f by e.
                corner = times(i, x) == r(x)
                check(corner == (not separated), 'corner equality', modulus)
                check(all(times(i, r(t)) == r(times(i, t)) for t in pts) == corner,
                      'commuting root', modulus)
                # The scaled corner always contacts e. A contact-preserving
                # turn to an axial point would preserve a contact on its line.
                y = times(level, x)
                check(e in rows[y], 'point in the turn clause')
                axis = [t for t in pts if t != (O, O) and aligned(t, e)]
                check(all(rows[t].intersection(axis) for t in axis), 'axial contacts')
                own = any(aligned(y, t) for t in rows[y])
                check(own == separated == complex_case, 'own-line contact', modulus)
                results.append((separated, corner, own))
        print('F' + str(len(field)), len(results), 'root/sign tests. '
              'Separated, same corner, own-line contact', results[0])


def rational():
    # Both contact signs on Gaussian rationals. Only the coordinates in
    # the tests are sampled. The plane is not assumed closed under roots.
    candidates = sample() + [((2, 0), O), ((3, 4), I), (inverse((3, 4)), O)]
    units = (E, I, neg(I), neg(E), (2, 0), (1, 2), inverse((3, 4)))
    counts = []
    for target in (neg(E), E):
        def hit(x, y):
            return pairing(x, y) == target

        accepted, tested, true_swaps = 0, 0, 0
        for e in candidates:
            n = scale(neg(E), e)
            f = scale(neg(E), turn(e))
            check(turn(f) == e and turn(n) == f, 'predecessor via turn')
            tests = hit(e, e), hit(n, e)
            unit = sum(map(norm, e)) == 1
            check(tests == (unit and target == E, unit and target == neg(E)), 'unit', e)
            accepted += int(any(tests))
            for a, y in product(units, candidates):
                left = hit(scale(a, e), turn(y))
                check(left == hit(scale(a, y), turn(n)), 'swap', a, e, y)
                check(left == hit(e, turn(scale(a, y))), 'balance', a, e, y)
                tested += 1
                true_swaps += int(left)
        check(0 < accepted < len(candidates) and 0 < true_swaps < tested, 'vacuous test')
        counts.append((accepted, tested, true_swaps))
        # A parallel dilation followed by translation sends 0 to e but
        # does not stay along f. Its predecessor gives the wrong answer.
        half = inverse((2, 0))
        wrong = scale(neg(half), UNIT)
        y = (O, target)
        check(add(E, mul((2, 0), wrong[0])) == O, 'dilated predecessor')
        check(hit(UNIT, turn(y)) and not hit(y, turn(wrong)), 'lost along test')
        # A non-unit marking can pass the ordinary axial contact test.
        big = ((2, 0), O)
        k = (mul(target, half), O)
        check(hit(k, big) and not hit(big, big) and not hit(scale(neg(E), big), big),
              'unscaled reference mistaken for unit')
    print('Gaussian rationals, marks per sign', len(candidates),
          'and (accepted, swaps, true swaps)', counts, 'negative controls passed.')


if __name__ == '__main__':
    finite()
    root_controls()
    rational()
