"""Test the unmarked contact equality without appealing to a selected solution."""
from itertools import product
import unittest
from test_transport_examples import graph, walks, nineteen, clique_extension, evaluate


def all_edges(rows):
    pts=range(len(rows))
    adj={xy:set() for xy in product(pts,repeat=2)}
    for e in pts:
        if e in rows[e]:
            for pair,edges in graph(rows,e).items():
                adj[pair].update(edges)
    return adj


def components(adj):
    result={}
    for start in adj:
        if start not in result:
            component=frozenset(walks(adj,start))
            for pair in component:
                result[pair]=component
    return result


def inspect(rows):
    # Compute the right side of the contact equation from each start x.
    groups=components(all_edges(rows))
    uncovered=set()
    collisions=set()
    errors=set()
    for (x,y),block in groups.items():
        blank=any(not rows[o] for a,o in block)
        if rows[y] and not blank:
            uncovered.add((x,y))
        reconstructed=set()
        for u,z in block:
            if x==u:
                if rows[y]!=rows[z]:
                    collisions.add((x,y,z))
                if blank:
                    reconstructed.update(rows[z])
        if rows[y]!=reconstructed:
            errors.add((x,y))
    return uncovered,collisions,errors


def plane(p):
    pts=list(product(range(p),repeat=2))
    return pts,[{j for j,(c,d) in enumerate(pts) if (a*c+b*d)%p==1} for a,b in pts]


class RecenterExamples(unittest.TestCase):
    def test_null(self):
        for n in (0,1,2):
            self.assertEqual(inspect([set() for _ in range(n)]),(set(),set(),set()))

    def test_coverage(self):
        rows=[r&set(range(10)) for r in clique_extension()[:10]]
        self.assertEqual(evaluate(rows,1)[1],(True,False,True))
        uncovered,collisions,errors=inspect(rows)
        self.assertIn((0,1),uncovered)
        self.assertEqual(len(uncovered),90)
        self.assertEqual(collisions,set())
        self.assertEqual(errors,uncovered)

    def test_cancellation(self):
        rows=nineteen()
        self.assertEqual(evaluate(rows,1)[1],(True,True,False))
        uncovered,collisions,errors=inspect(rows)
        self.assertEqual(uncovered,set())
        self.assertIn((1,1,0),collisions)
        self.assertEqual(len(errors),361)
        self.assertEqual(walks(all_edges(rows),(1,1))[1,0],[(1,1),(7,4),(1,0)])
        self.assertIn(1,rows[1])
        self.assertNotIn(1,rows[0])

    def test_split(self):
        # All directed relations on three points, including repeated rows.
        for code in range(1<<9):
            rows=[{j for j in range(3) if code & (1<<(3*i+j))} for i in range(3)]
            uncovered,collisions,errors=inspect(rows)
            self.assertEqual(not errors,not uncovered and not collisions,code)
            if not errors and any(rows):
                self.assertTrue(any(i in row for i,row in enumerate(rows)))

    def test_increments(self):
        # These two planes realize only a subset of the differences.
        for p in (3,7):
            pts,rows=plane(p)
            blocks=components(all_edges(rows))
            def delta(x,y):
                return tuple((b-a)%p for a,b in zip(pts[x],pts[y]))
            for (x,y),block in blocks.items():
                self.assertEqual({delta(u,v) for u,v in block},{delta(x,y)})
            uncovered,collisions,errors=inspect(rows)
            self.assertFalse(collisions)
            self.assertEqual(errors,uncovered)
            self.assertEqual(len(errors),(p*p-1)**2//2)
            for e,row in enumerate(rows):
                if e in row:
                    self.assertEqual(len(blocks[0,e]),p*p)


if __name__=='__main__':
    unittest.main()
