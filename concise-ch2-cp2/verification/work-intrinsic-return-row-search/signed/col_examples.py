"""Exact tests of the ternary relation, small symmetry groups and the site boundary."""
from itertools import combinations, combinations_with_replacement, permutations, product
from examples import check
from shift_examples import site_tests


def incidence(q):
    """Build the triple table from the literal formula with no marked directions."""
    pts = range(len(q))
    radial = [sum(1 << y for y in pts if q[x] == q[y] or not q[x] & q[y]) for x in pts]
    def col(x,y,z):
        return bool((radial[x] & (1 << y) and radial[x] & (1 << z) and radial[y] & (1 << z))
                    or (q[x] & q[y] & q[z]))
    table = tuple(tuple(tuple(col(x,y,z) for z in pts) for y in pts) for x in pts)
    # Compare with the independent directional definition, using actual radial probes.
    rays = [sum(1 << y for y in pts if x == y or not q[x] & q[y]) for x in pts]
    pencils = {tuple(q[x] & rays[k] for x in pts) for k in pts if q[k]}
    return table, pencils


def actions(table):
    """Enumerate by classes of equal slices, including repeated names.

    A total and onto exact action sends equal slices to equal slices.
    This also applies to its converse, so it permutes their classes.
    Saturate a permutation by allowing all names of the output class.
    """
    pts = range(len(table))
    rep = tuple(table.index(row) for row in table)
    names = tuple(dict.fromkeys(rep))
    # The relation is symmetric. On the quotient a permutation is bijective
    # on multisets. Preserving the true triples then also preserves the false ones.
    triples = [(a,b,c) for a,b,c in combinations_with_replacement(names,3) if table[a][b][c]]
    if all(table[x][x][y] for x,y in product(names,repeat=2)):
        triples = [t for t in triples if len(set(t)) == 3]
    for perm in permutations(names):
        mapping = dict(zip(names,perm))
        if all(table[mapping[x]][mapping[y]][mapping[z]] for x,y,z in triples):
            yield tuple(mapping[r] for r in rep)


def same_table(q,p):
    return all(bool(q[x] & (1<<y)) == bool(q[p[x]] & (1<<p[y]))
               for x,y in product(range(len(q)),repeat=2))


def test_small():
    cells = tuple(combinations_with_replacement(range(1,5),2))
    examined = sites = free = 0
    for mask in range(1<<len(cells)):
        q = [0]*5
        for i,(x,y) in enumerate(cells):
            if mask & (1<<i):
                q[x] |= 1<<y
                q[y] |= 1<<x
        q = tuple(q)
        t,pencils = incidence(q)
        group = list(actions(t))
        # The free condition uses a witness outside the line for every placement.
        moving = [p for p in group if all(not all(t[x][p[x]]) for x in range(5))]
        free += bool(moving)
        examined += 1
        trials = list(site_tests(q))
        if not trials:
            continue
        check(len(set(t)) == 5)
        check(all(t[x][y][z] == any(d[x] == d[y] == d[z] for d in pencils)
                  for x,y,z in product(range(5),repeat=3)))
        check(all(not q[p[0]] for p in group))
        check(len(group) == 24 and sum(same_table(q,p) for p in group) == 8)
        check(all(all(point) == bool(moving) for _,_,_,point in trials))
        sites += 1
    check(sites == 3 and free == 206)
    print(f'{examined} five-point tables, {sites} with sites, each has 8 contact and 24 triple '
          f'symmetries, every triple symmetry fixes the blank. {free} tables pass movement alone.')


def partition(r):
    return tuple(r.index(u) for u in r)


def pairs(q):
    """Exhaust the forward paired actions on the nine-point comparison plane.

    There are four blocks of size two and one singleton. Exhaust all onto
    relations on each block, including nondeterministic ones. For a given
    first leg the maximal possible second leg decides whether any exists.
    """
    pts = range(len(q))
    line = [sum(1<<y for y in pts if q[x] == q[y] or not q[x] & q[y]) for x in pts]
    blocks = {tuple(i for i in pts if line[i] == l) for l in line}
    check(sorted(map(len,blocks)) == [1,2,2,2,2])
    choices = []
    for block in blocks:
        mask = sum(1<<u for u in block)
        rows = [1<<u for u in block]
        if len(block) == 2:
            rows.append(mask)
        choices.append([dict(zip(block,c)) for c in product(rows,repeat=len(block))
                        if c[0] | c[-1] == mask])
    for rel in product(*choices):
        left = {i:r for d in rel for i,r in d.items()}
        right = {y:sum(1<<v for v in pts if line[v] == line[y] and
                       all(left[x] & q[v] == left[x] for x in pts if q[y] & (1<<x)))
                 for y in pts}
        if all(right.values()) and all(any(r & (1<<v) for r in right.values()) for v in pts):
            yield left,right


def test_affine():
    pts = range(9)
    coords = list(product(range(3),repeat=2))
    q = tuple(sum(1<<y for y,(u,v) in enumerate(coords) if (a*u+b*v)%3 == 2)
              for a,b in coords)
    table,pencils = incidence(q)
    check(len(set(table)) == 9)
    for x,y,z in product(pts,repeat=3):
        (a,b),(c,d),(u,v) = coords[x],coords[y],coords[z]
        check(table[x][y][z] == (((c-a)*(v-b)-(d-b)*(u-a))%3 == 0))
        check(table[x][y][z] == any(r[x] == r[y] == r[z] for r in pencils))
    classes = {partition(r) for r in pencils}
    check(len(classes) == 4)
    minus = tuple(coords.index((-x%3,-y%3)) for x,y in coords)
    group = set(actions(table))
    free = translations = moving = fixedDirections = 0
    for p in group:
        check(all(table[x][y][z] == table[p[x]][p[y]][p[z]] for x,y,z in product(pts,repeat=3)))
        for x,y in combinations(pts,2):
            check(sum(d[x] == d[y] for d in classes) == 1)
        pull = {d:partition(tuple(d[y] for y in p)) for d in classes}
        check(set(pull.values()) == classes)
        fixedDirections += all(k == v for k,v in pull.items())
        # Conjugate the half turn by p, then recover the test on original directions.
        conj = tuple(p.index(minus[p[x]]) for x in pts)
        check(conj in group and all(partition(tuple(d[y] for y in conj)) == d for d in classes))
        if p[0]:
            check(conj[0])
            moving += 1
        deranged = all(not all(table[x][p[x]]) for x in pts)
        check(deranged == all(x != p[x] for x in pts))
        free += deranged
        a,b = coords[p[0]]
        if (a,b) != (0,0) and all(coords[p[x]] == ((a+u)%3,(b+v)%3)
                                   for x,(u,v) in enumerate(coords)):
            translations += 1
            check(deranged)
    # By transitivity of GL(2,3) on the eight nonzero vectors, each
    # stabilizer has order six. Removing the identity leaves 8*5 incidences,
    # two per linear part with a fixed line. Six offsets miss the image of I-A.
    expectedFree = 8 + (8*5//2)*6
    check((len(group),moving,free,fixedDirections,translations) == (432,384,expectedFree,18,8),
          len(group),moving,free,fixedDirections,translations)
    # The common-column requirement is independent of the movement test.
    motions = list(pairs(q))
    check(len(motions) == 2)
    for e in range(1,9):
        targets = {a for h,g in motions for j,k in motions for u,v,a in product(pts,repeat=3)
                   if h[e] & (1<<u) and g[v] & (1<<e) and j[u] & (1<<a) and k[v] & (1<<e)}
        check(targets == {e} and minus[e] != e)
    # Duplicate a live row and a blank row. Re-evaluate the literal formula
    # on names and verify every choice in a saturated translating action.
    names = tuple(pts)+(0,1)
    qdup = tuple(sum(1<<j for j,y in enumerate(names) if q[x] & (1<<y)) for x in names)
    dup,_ = incidence(qdup)
    shift = tuple(coords.index(((a+1)%3,b)) for a,b in coords)
    relation = [(x,y) for x,a in enumerate(names) for y,b in enumerate(names) if shift[a] == b]
    check(len(set(dup)) == 9 and len(relation) > len(names))
    for (x,u),(y,v),(z,w) in product(relation,repeat=3):
        check(dup[x][y][z] == dup[u][v][w])
    print(f'Affine plane over F3, {len(group)} exact triple symmetries, {moving} move the blank, '
          f'{free} move every row, {fixedDirections} fix all directions. '
          f'{len(motions)} paired actions, no shared-column move to the negative on any axis. '
          f'{len(relation)} placements on 11 names checked.')


if __name__ == '__main__':
    test_small()
    test_affine()
