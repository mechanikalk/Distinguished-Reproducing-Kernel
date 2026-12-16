"""Exact finite checks of the single-table path test. No compiler invocation."""
from collections import Counter
from itertools import permutations, product

from examples import E, I, O, add, check, cube, mul, neg, norm, star


def literal_paths():
    """Enumerate the three-point tables with distinct rows.

    A total onto motion preserving all entries must give equal rows to
    any two images of a point. Distinct rows therefore make it a permutation.
    """
    pts = range(3)
    perms = list(permutations(pts))
    counts = Counter()
    for cells in product(pts, repeat=9):
        rows = tuple(cells[a:a+3] for a in (0, 3, 6))
        if len(set(rows)) != 3:
            continue
        counts['separated'] += 1
        group = [p for p in perms if tuple(rows[x][y] for x in p for y in p) == cells]
        center = [p for p in group if all(p[q[a]] == q[p[a]] for q in group for a in pts)]
        check(center[0] == (0, 1, 2), 'identity')
        if len(center) == 1:
            continue
        counts['nontrivial'] += 1

        def read(x, y):
            return tuple(rows[x][p[y]] for p in center)

        together = separate = identity = True
        for b in pts:
            before = {read(rows[a][b], rows[b][c]) for a, c in product(pts, repeat=2)}
            after = {read(rows[d][b], rows[b][d]) for d in pts}
            together &= before <= after
            covered = [{s[j] for s in before} <= {s[j] for s in after} for j in range(len(center))]
            separate &= all(covered)
            identity &= covered[0]
        check(not together or separate, 'one endpoint implies separate endpoints')
        check(not separate or identity, 'identity must be tested')
        counts['joint'] += together
        counts['only_separate'] += separate and not together
        counts['only_identity'] += identity and not separate
        if rows == ((0, 0, 1), (2, 2, 2), (1, 0, 0)):
            check(center == [(0, 1, 2), (2, 1, 0)], 'wrong center')
            check(separate and not together, 'common endpoint matters')
            path = read(rows[0][0], rows[0][2])
            replies = [read(rows[d][0], rows[0][d]) for d in pts]
            check(path == (0, 0) and replies == [(0, 1), (1, 0), (2, 2)], 'witness')
            counts['witness'] += 1
    check(counts == Counter(separated=17550, nontrivial=486, joint=90,
                            only_separate=24, only_identity=42, witness=1), counts)
    print(dict(counts))


def cubic_paths():
    """Compact cubic on the line over F_11[i], in exact field arithmetic.

    Scalar unit phases give test motions. The field is only a finite
    calculation of the readings, with no claim of a marked return.
    """
    pts = tuple(product(range(11), repeat=2))

    def mod(x):
        return x[0] % 11, x[1] % 11

    def pairing(x, y):
        return mod(mul(x, star(y)))

    def label(q):
        return mod(cube(add(E, q)))

    def value(x, y):
        return label(pairing(x, y))

    phases = [E, mod(neg(E)), I]
    phases += [p for p in pts if norm(p) % 11 == 1 and p not in phases]
    check(len(phases) == 12, 'wrong norm group')
    # Sign readings may agree on two conjugate values. All phases
    # distinguish these two even with the cubic applied.
    readings = {q: tuple(value(q, p) for p in phases) for q in pts}
    check(len(set(readings.values())) == len(pts), 'phase collision')
    signs = {}
    for q, row in readings.items():
        signs.setdefault(row[:2], set()).add(q)
    ambiguous = [s for s in signs.values() if len(s) > 1]
    check(ambiguous == [{(0, 5), (0, 6)}], ambiguous)

    # Fix the live middle point 1. Compare all a -> 1 -> c with d -> 1 -> d.
    edges = {x: (value(x, E), value(E, x)) for x in pts}
    replies = {pairing(u, v) for u, v in edges.values()}
    check(replies == {mod(mul(u, u)) for u, _ in edges.values()}, 'reverse edge')
    outputs = {u for u, _ in edges.values()}
    probes = 0
    for x, y in product(outputs, repeat=2):
        q = pairing(x, y)
        for p, expected in zip(phases, readings[q]):
            check(value(x, mod(mul(p, y))) == expected, 'center comparison')
            check(value(mod(mul(p, x)), mod(mul(p, y))) == value(x, y), 'motion')
            probes += 1
    # Count paths with and without a common endpoint, using the complete
    # tuple of phase readings and independently the product equation.
    signatures = {readings[q] for q in replies}
    done = missed = 0
    for a, c in product(pts, repeat=2):
        q = pairing(edges[a][0], edges[c][1])
        ok = readings[q] in signatures
        check(ok == (q in replies), 'path comparison')
        if ok:
            done += 1
        else:
            missed += 1
    check(done and missed and done + missed == 121**2, 'missing controls')
    print(probes, 'central comparisons,', done, 'closed paths,', missed, 'obstructed paths')


if __name__ == '__main__':
    literal_paths()
    cubic_paths()
