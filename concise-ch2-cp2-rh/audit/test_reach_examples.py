"""Finite checks of conditional path preservation, separate from Lean."""
from itertools import product, permutations
import unittest

from test_exact import finite
from test_live_inputs import small
from test_sample_tables import compare
from test_report_examples import plane


def inspect_table(rows, e):
    pts = range(len(rows))
    live = {x for x in pts if rows[x]}
    axes, reads, paths, *_ = finite(rows)
    dirs = [{k for k in pts if x in axes[k]} for x in pts]

    def preserves(path):
        return all(any(dirs[i] <= dirs[j] for j in rows[u] & rows[v])
                   for x, y in product(pts, repeat=2) for i in rows[x] & rows[y]
                   for u in path[x] for v in path[y])

    pairs = {(k, y) for k, y in product(live, repeat=2) if not rows[k] & rows[y]}
    possible = {(k, y): {a for a in pts if a in paths[a,k][y]} for k, y in pairs}
    passing = {p: {a for a in possible[p] if preserves(paths[a,p[0]])} for p in pairs}
    ax = all(all(paths[a,b]) for a in live for b in axes[a] & live)
    connected = all(any(rows[a] & rows[z] and rows[z] & rows[x] for z in live)
                    for a, x in product(live, repeat=2))
    sym = all((x in rows[y]) == (y in rows[x]) for x,y in product(pts,repeat=2))
    boxed = all((rows[k] == rows[x]) == (x in axes[k] and reads[k][x] == reads[k][k])
                for k,x in product(pts,repeat=2))
    resolved = all(reads[k][x] or any(not rows[o] and reads[k][x] == reads[k][o] for o in pts)
                   for k,x in product(pts,repeat=2))
    (_, _, _, _, _, full, exchange, gap_count, _) = compare(rows)
    (loop, missing, _, common, law), triples, comparisons = small(rows,e)
    tests = (loop, missing, sym, boxed, resolved, all(passing.values()), exchange[e], common, law)
    return tests, possible, passing, gap_count, full, connected, ax, triples, comparisons


def canonical(rows):
    def relabel(p):
        return tuple(tuple(j for j,x in enumerate(p) if x in rows[y]) for y in p)
    return min(relabel((0,1)+tail) for tail in permutations(range(2,len(rows))))


def marked_tables(n):
    # report_null ensures a blank, and e is self-contacting, hence distinct.
    pairs = [(x,y) for x in range(1,n) for y in range(x,n) if (x,y) != (1,1)]
    for mask in range(1 << len(pairs)):
        rows = [set() for _ in range(n)]
        rows[1].add(1)
        for i,(x,y) in enumerate(pairs):
            if (mask >> i) & 1:
                rows[x].add(y)
                rows[y].add(x)
        yield rows


def survivors(n):
    seen = kept = fail = 0
    orbit = set()
    for rows in marked_tables(n):
        seen += 1
        live = [k for k,r in enumerate(rows) if r]
        if all(k in rows[k] for k in live):
            continue
        axes = [{x for x,v in enumerate(rows) if r == v or not r & v} for r in rows]
        # With a blank the boxed law forces every live row to hit its own direction.
        if any(not rows[k] & axes[k] for k in live):
            continue
        if any(all(a & axes[k] != b & axes[k] for k in live) for a,b in product(rows,repeat=2)):
            continue
        tests = inspect_table(rows,1)[0]
        if all(tests[:5]+tests[6:]):
            kept += 1
            if not tests[5]:
                fail += 1
                orbit.add(canonical(rows))
    return seen, kept, fail, sorted(orbit)


class CoverageExamples(unittest.TestCase):
    def test_minimum(self):
        self.assertEqual([survivors(n) for n in range(2,6)],
                         [(1,0,0,[]),(4,0,0,[]),(32,0,0,[]),(512,0,0,[])])
        seen, other, failed, types = survivors(6)
        self.assertEqual((seen,other,failed),(16384,36,36))
        self.assertEqual(types,[((),(1,2,3),(1,2,4),(1,3,5),(2,5),(3,4)),
                                ((),(1,2,3),(1,2,4),(1,5),(2,5),(3,4))])
        for form in types:
            tests, possible, _, n, old, connected, ax, *_ = inspect_table([set(r) for r in form],1)
            self.assertEqual(tests,(True,True,True,True,True,False,True,True,True))
            self.assertFalse(any(possible.values()))
            self.assertGreater(n,0)
            self.assertTrue(connected)
            self.assertFalse(old or ax)

    def test_six(self):
        # Blank 0 and five live rows. Four ordered disjoint pairs.
        rows = [set(),{1,3,5},{4,5},{1,3,4},{2,3},{1,2}]
        tests, possible, passing, n, old, connected, ax, triples, count = inspect_table(rows,1)
        self.assertEqual(tests,(True,True,True,True,True,False,True,True,True))
        self.assertEqual((n,triples,count),(4,6,60))
        self.assertEqual(possible,{p:set() for p in [(2,4),(2,5),(4,2),(5,2)]})
        self.assertEqual(possible,passing)
        self.assertTrue(connected)
        self.assertFalse(old or ax)

    def test_nine(self):
        rows = [{3*j+(-u-i*j)%3 for j in range(3)} for i in range(3) for u in range(3)]
        tests, _, passing, n, old, connected, ax, *_ = inspect_table(rows,0)
        self.assertEqual(tests,(True,True,True,True,True,True,True,False,True))
        self.assertTrue(all(passing.values()) and old and connected and ax)
        self.assertEqual(n,18)

    def test_sixteen(self):
        pts, rows = plane(True)
        tests, _, passing, n, old, connected, ax, *_ = inspect_table(rows,pts.index((1,0)))
        self.assertEqual(tests,(True,True,True,False,True,True,True,True,True))
        self.assertTrue(all(passing.values()) and old and connected and ax)
        self.assertEqual(n,30)


if __name__ == '__main__':
    unittest.main()
