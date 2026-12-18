"""Independent finite checks of the return and unit tests."""
from itertools import combinations_with_replacement, product
import unittest

from test_exact import finite
from test_live_inputs import triangle


def compare(rows):
    axes, reads, paths, changes, _, cells, _, _ = finite(rows)
    pts = range(len(rows))
    live = [x for x in pts if rows[x]]
    dirs = [{k for k in pts if x in axes[k]} for x in pts]
    represent = all(any(reads[k][x] == reads[k][v] and
                        (x not in rows[k] or k in rows[v]) for v in axes[k])
                    for k in live for x in pts)

    def shared(path):
        return all(path) and all(any(dirs[t] <= dirs[s] for s in rows[u] & rows[v])
            for x, y in product(pts, repeat=2) for t in rows[x] & rows[y]
            for u in path[x] for v in path[y])

    gaps = [(k,y) for k,y in product(live, repeat=2) if not rows[k] & rows[y]]
    keeps = {(a,k) for (a,k),path in paths.items() if shared(path)}
    step = all(any(a in paths[a,k][y] and (a,k) in keeps for a in pts) for k,y in gaps)
    miss = any(x not in rows[x] for x in live)
    witness = any(x not in rows[x] and axes[x] & rows[x] for x in live)

    def negative(k,x,v):
        return (reads[k][x] == reads[k][v] and k not in rows[v] and
                (not rows[v] or all(any(v in axes[a] and a in paths[a,v][y] and
                (a,v) in changes for a in pts) for y in axes[k] if rows[y])))

    split = all((k in rows[x] if x in rows[k] else any(negative(k,x,v) for v in pts))
                for k in live for x in pts)

    def unit(e):
        places = [a for a in pts if a in paths[e,a][e]]
        return all(e in rows[z] for a,b in product(places, repeat=2) for x in pts
                   for u in paths[e,a][x] if e in paths[e,b][u]
                   for w in paths[e,b][x] for z in paths[e,a][w])

    marks = {e:unit(e) for e in live if e in rows[e]}
    return (cells, miss, witness, split, represent, step, marks, len(gaps), paths)


class SampleTables(unittest.TestCase):
    def test_small(self):
        count = 0
        for n, sym in [(3,False),(4,True)]:
            pts = range(n)
            pairs = list(combinations_with_replacement(pts,2) if sym else product(pts,repeat=2))
            for mask in range(1 << len(pairs)):
                rows = [set() for _ in pts]
                for bit,(x,y) in enumerate(pairs):
                    if (mask >> bit) & 1:
                        rows[x].add(y)
                        if sym:
                            rows[y].add(x)
                cells, miss, witness, split, read, step, marks, _, _ = compare(rows)
                self.assertEqual(miss and cells, witness and split, rows)
                if miss:
                    for unit in marks.values():
                        self.assertEqual(cells, read and step and unit, rows)
                count += 1
        self.assertEqual(count,1536)

    def test_internal_witness(self):
        rows = triangle()
        rows[4].remove(4)
        cells, miss, witness, split, read, step, marks, gaps, _ = compare(rows)
        self.assertTrue(miss and split and step and marks[1])
        self.assertFalse(cells or witness or read)
        self.assertEqual(gaps,0)

    def test_nontrivial_cycle(self):
        # Three directions with three nonblank points apiece.
        rows = [set()] + [{1+3*j+(-u-i*j)%3 for j in range(3)}
                          for i in range(3) for u in range(3)]
        cells, miss, witness, split, read, step, marks, gaps, paths = compare(rows)
        self.assertTrue(cells and miss and witness and split and read and step and marks[1])
        self.assertEqual(gaps,18)
        # 1 -> 2 -> 3 -> 2 -> 1 closes at 1. The two changes are inverse.
        left, right = paths[2,3], paths[2,1]
        self.assertEqual([left[1],left[2],right[3],right[2]], [{2},{3},{2},{1}])
        for x in range(10):
            out = {x}
            for change in (left,left,right,right):
                out = {y for t in out for y in change[t]}
            self.assertEqual(out,{x})

    def test_missing_step(self):
        # With only two points per direction, the nonidentity multiplier
        # has no square root. Projection and exchange at the mark survive.
        rows = [set()] + [{1+2*j+(-u-i*j)%2 for j in range(2)}
                          for i in range(2) for u in range(2)]
        cells, miss, _, _, read, step, marks, gaps, _ = compare(rows)
        self.assertTrue(miss and read and marks[1])
        self.assertEqual(gaps,4)
        self.assertFalse(cells or step)


if __name__=='__main__':
    unittest.main()
