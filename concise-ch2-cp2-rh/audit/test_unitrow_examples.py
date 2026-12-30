"""Exact finite checks on the direction of the contact equality and unit-row tests."""
from functools import lru_cache
from itertools import product
import unittest

from test_recenter_examples import all_edges, components, inspect, plane
from test_reread_examples import changes, directions, nineteen, clique_extension


def reverse(rows):
    """All failures of Q(t,y) iff the return from start x hits column t."""
    points=range(len(rows))
    cols=[{t for t in points if y in rows[t]} for y in points]
    bad=set()
    for (x,y),block in components(all_edges(rows)).items():
        returned=set()
        if any(not rows[o] for a,o in block):
            for u,z in block:
                if u==x:
                    returned.update(rows[z])
        if cols[y]!=returned:
            bad.add((x,y))
    return bad


def read_tests(rows):
    """Use symmetric inputs with distinct rows for paired enumeration."""
    axes=directions(rows)
    pts=range(len(rows))
    pairs=list(changes(rows,axes))
    assert pairs
    signature={(x,y):tuple(y in rows[H[x]] for H,G in pairs) for x,y in product(pts,repeat=2)}

    @lru_cache(None)
    def names(k,x,y):
        return {a for a in axes[k] if signature[k,a]==signature[x,y]}

    @lru_cache(None)
    def read(k,x,y):
        return {a for a in names(k,x,y) if not rows[a] or any(signature[x,y])}

    def returned(k,x,y,marks):
        return any(all((x in rows[y])==(i in read(i,v,u)) for i in marks) and
                   all(names(k,H[x],G[y])==read(k,v,u) for H,G in pairs)
                   for u in pts if u in read(k,k,u) for v in read(k,u,k))

    units=[k for k in pts if k in rows[k]]
    live=[k for k in pts if rows[k]]
    small=all(returned(k,k,x,[]) for k,x in product(units,pts))
    full=all(returned(k,x,y,units) for k,x,y in product(live,pts,pts))
    return small,full


class UnitRowExamples(unittest.TestCase):
    def test_unit_row_strictly_weaker_by_itself(self):
        # Unit 0 contacts itself and 1. At reference 1 no aligned name is a contact.
        rows=[{0,1},{0},set()]
        self.assertEqual(read_tests(rows),(True,False))
        self.assertEqual(directions(rows)[1],{1,2})
        self.assertNotIn(1,directions(rows)[0])
        self.assertIn((2,1),reverse(rows))

    def test_coverage_and_cancellation(self):
        for rows in ([r&set(range(10)) for r in clique_extension()[:10]],nineteen()):
            self.assertEqual(read_tests(rows),(True,True))
            self.assertTrue(reverse(rows))
            self.assertEqual(reverse(rows),inspect(rows)[2])

    def test_directed(self):
        # Includes nonsymmetric and duplicate rows. This part does not
        # treat arbitrary relations as permutations.
        for code in range(1<<9):
            rows=[{j for j in range(3) if code & (1<<(3*i+j))} for i in range(3)]
            symmetric=all((j in rows[i])==(i in rows[j]) for i,j in product(range(3),repeat=2))
            self.assertEqual(not reverse(rows),symmetric and not inspect(rows)[2],code)

    def test_empty(self):
        self.assertEqual(read_tests([set()]),(True,True))
        self.assertFalse(reverse([set()]))

    def test_reading_failure(self):
        rows=plane(3)[1]
        self.assertEqual(read_tests(rows),(False,False))


if __name__=='__main__':
    unittest.main()
