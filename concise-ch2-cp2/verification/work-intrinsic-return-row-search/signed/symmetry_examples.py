"""Exact finite controls for single-face symmetries. No Lean or external packages."""
from itertools import product

from cell_examples import E, O, S, add, check, inv0, mul, pair, star
from calibration_examples import scale
from face_examples import ZERO, UNIT, OTHER, compact, partner, names, neg, opposite, sample


def motion(x, swap, sx, sy, reverse):
    a, b = x[::-1] if swap else x
    if reverse:
        a, b = star(a), star(b)
    return neg(a) if sx else a, neg(b) if sy else b


def shortlist(points, table):
    # Consider every function consistent with the diagonal of this table.
    # Repetition is permitted. Neither the pairing nor the other table
    # is used to decide which functions to retain.
    colors = {}
    matrix = tuple(tuple(colors.setdefault(table(x, y), len(colors)) for y in points)
                   for x in points)
    indices = range(len(points))
    targets = [tuple(j for j in indices if matrix[i][i] == matrix[j][j]) for i in indices]
    order = [(i, j) for i in indices for j in indices if i != j]
    direct, reverse = set(), set()
    count = 0
    for f in product(*targets):
        count += 1
        if all(matrix[i][j] == matrix[f[i]][f[j]] for i, j in order):
            direct.add(f)
        if all(matrix[i][j] == matrix[f[j]][f[i]] for i, j in order):
            reverse.add(f)
    check(count == 4**8, 'diagonal candidates', count)
    return direct, reverse


def extend_columns(points, table, candidates, reverse):
    # Close under x -> x/h(x,x) and test every possible extension.
    more = tuple(scale(inv0(pair(x, x)), x) for x in points[5:])
    full = points + more
    check(len(set(full)) == 13, 'extra columns')
    for x in full[1:]:
        check(scale(inv0(pair(x, x)), x) in full, 'closure')
    cells = tuple(tuple(table(x, y) for y in full) for x in full)
    choices = [tuple(i for i in range(len(full)) if cells[j][j] == cells[i][i])
               for j in range(len(full))]
    check(all(max(c) < len(points) for c in choices[:len(points)]), 'old diagonals')
    check(all(len(c) == 4 and min(c) >= len(points) for c in choices[len(points):]),
          'new diagonals')
    pairs = [(i, j) for i in range(len(full)) for j in range(len(full))
             if max(i, j) >= len(points)]
    result = []
    for f in candidates:
        for tail in product(*choices[len(points):]):
            g = f + tail
            if all(cells[i][j] == (cells[g[j]][g[i]] if reverse else cells[g[i]][g[j]])
                   for i, j in pairs):
                result.append(f)
    return result


def finite_axes():
    for skew, size in ((S, 32), (add(S, S), 8)):
        points = (ZERO, UNIT, opposite(UNIT), OTHER, opposite(OTHER),
                  (skew, O), (neg(skew), O), (O, skew), (O, neg(skew)))
        direct, reverse = shortlist(points, compact)
        check((direct, reverse) == shortlist(points, partner), 'finite face discrepancy')
        check(len(direct) == len(reverse) == size, 'axis sizes', skew, len(direct), len(reverse))
        for rev, found in enumerate((direct, reverse)):
            expected = {tuple(points.index(motion(x, *m, rev)) for x in points)
                        for m in product((False, True), repeat=3)}
            genuine = {f for f in found if all(
                (pair(y, x) if rev else pair(x, y)) == pair(points[f[i]], points[f[j]])
                for i, x in enumerate(points) for j, y in enumerate(points))}
            check(genuine == expected and len(genuine) == 8, 'pairing', skew, rev)
            if skew == S:
                for table in (compact, partner):
                    extensions = extend_columns(points, table, found, rev)
                    check(set(extensions) == expected and len(extensions) == 8,
                          'unique extensions', table, rev)
            check(all(len(set(f)) == len(f) for f in found), 'nonbijective', skew, rev)
        check((direct == reverse) == (skew == S), 'order loss', skew)
        print('skew coefficient', skew[1], 'each face, each order:', size,
              'of 65536 candidates,', size-8, 'extra on this restriction')


def column_checks():
    n = 0
    for move in product((False, True), repeat=4):
        def image(x):
            return motion(x, *move)
        for x in sample():
            if x == ZERO:
                check(image(x) == ZERO, 'zero')
                continue
            a = pair(x, x)
            y = scale(inv0(a), x)
            u, v = image(x), image(opposite(x))
            check(pair(x, y) == E and mul(a, pair(y, y)) == E, 'column', x)
            for table in (compact, partner):
                t = y if table is compact else opposite(y)
                for old, new in ((x, u), (opposite(x), v)):
                    args = (image(t), new) if move[3] else (new, image(t))
                    check(table(old, t) == table(*args), 'probe reading', x, move)
                p = image(t) if table is compact else opposite(image(t))
                check(pair(u, u) == pair(v, v) == a and mul(a, pair(p, p)) == E, 'norm')
                check(pair(u, p) == E and pair(v, p) == neg(E), 'unit and opposite')
                check(scale(a, p) == u == opposite(v), 'Gram equality', x, u, v)
                n += 1
    print('normalized column tests:', n)


def chain(a, b):
    by_input = {}
    for x, y in b:
        by_input.setdefault(x, set()).add(y)
    return {(x, z) for x, y in a for z in by_input.get(y, ())}


def transpose(r):
    return {(y, x) for x, y in r}


def duplicate_names():
    points = sample()
    rows = {(x, y) for p in points for x, y in product(names(p), repeat=2)}
    actions, originals = [], []
    for m in product((False, True), repeat=3):
        raw = {(x, (motion(p, *m, False), 0)) for p in points for x in names(p)}
        completed = chain(raw, rows)
        check(chain(raw, transpose(raw)) == rows, 'first inverse')
        check(chain(transpose(raw), raw) < rows, 'missing duplicate control')
        check(len(raw) == 50 and len(completed) == 100, 'representative counts')
        for (x, u), (y, v) in product(raw, repeat=2):
            for table in (compact, partner):
                check(table(x[0], y[0]) == table(u[0], v[0]), 'labels')
        check(chain(rows, completed) == chain(completed, rows) == completed, 'identity')
        check(chain(completed, transpose(completed)) == rows, 'left inverse')
        check(chain(transpose(completed), completed) == rows, 'right inverse')
        actions.append(completed)
        originals.append(raw)
    for r, a in zip(originals, actions):
        check([b for b in actions if r <= b] == [a], 'unique completion')
    check(all(chain(r, s) in actions for r, s in product(actions, repeat=2)), 'closure')
    check(all(chain(chain(r, s), t) == chain(r, chain(s, t))
              for r, s, t in product(actions, repeat=3)), 'associativity')
    print('duplicate names: 8 actions, 64 compositions, 512 triples')


if __name__ == '__main__':
    finite_axes()
    print('adding four normalized columns: 8 unique extensions per face and order')
    column_checks()
    duplicate_names()
