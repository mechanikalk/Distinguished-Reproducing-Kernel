"""Independent finite test of the projection equality using connected components."""
from collections import deque
from itertools import product
import unittest
from test_reread_examples import directions, nineteen, clique_extension
from test_table_examples import evaluate


def graph(rows,e):
    pts=range(len(rows))
    axes=directions(rows)
    def same(k,x,y):
        return rows[x]&axes[k]==rows[y]&axes[k]
    transverse=[f for f in pts if rows[f] and rows[f].isdisjoint(axes[e])]
    # An invariant predicate is constant on each connected component.
    adj={xy:set() for xy in product(pts,repeat=2)}
    for x,y in adj:
        if not any(same(f,x,y) for f in transverse):
            continue
        for k in pts:
            if e not in rows[k]:
                continue
            for a,b in product(axes[e],repeat=2):
                if same(k,x,a) and same(k,y,b):
                    adj[x,y].add((a,b))
                    adj[a,b].add((x,y))
    return adj


def walks(adj,start):
    paths={start:[start]}
    todo=deque([start])
    while todo:
        p=todo.popleft()
        for q in sorted(adj[p]):
            if q not in paths:
                paths[q]=paths[p]+[q]
                todo.append(q)
    return paths


def errors(rows,e):
    adj=graph(rows,e)
    axis=directions(rows)[e]
    diff={}
    for a in sorted(axis):
        paths=walks(adj,(a,e))
        for b in sorted(axis):
            if ((a,b) in paths)!=(b in rows[e]):
                diff[a,b]=paths.get((a,b))
    return diff


class ProjectionExamples(unittest.TestCase):
    def test_disagreement(self):
        rows=nineteen()
        self.assertEqual(evaluate(rows,1)[1],(True,True,False))
        diff=errors(rows,1)
        self.assertEqual(len(diff),12)
        self.assertEqual(diff[1,0],[(1,1),(7,4),(1,0)])
        axes=directions(rows)
        self.assertTrue(rows[4] and not rows[4]&axes[1])
        self.assertEqual(rows[7]&axes[4],rows[4]&axes[4])
        for k,a,b in ((7,1,1),(1,1,0)):
            self.assertIn(1,rows[k])
            self.assertEqual(rows[7]&axes[k],rows[a]&axes[k])
            self.assertEqual(rows[4]&axes[k],rows[b]&axes[k])
        self.assertIn(1,rows[1])
        self.assertNotIn(0,rows[1])

    def test_common(self):
        rows=[r&set(range(10)) for r in clique_extension()[:10]]
        self.assertEqual(evaluate(rows,1)[1],(True,False,True))
        self.assertEqual(errors(rows,1),{})
        self.assertEqual(len(walks(graph(rows,1),(0,1))),1)

    def test_missing_diagonal(self):
        rows=[set(),{1,2,3},{1,2,3,4},{1,2,3,5},{2,4,5},{3,4,5}]
        self.assertEqual(evaluate(rows,1)[1],(True,True,False))
        self.assertEqual(errors(rows,1)[0,0],[(0,1),(4,5),(0,0)])

    def test_axial_sums(self):
        # The projection calculation can succeed even when cell return fails.
        for p in (3,7):
            points=list(product(range(p),repeat=2))
            rows=[{j for j,(c,d) in enumerate(points) if (a*c+b*d)%p==1} for a,b in points]
            self.assertEqual(errors(rows,p),{})
            adj=graph(rows,p)
            for increment in range(p):
                observed=set(walks(adj,(0,p*increment)))
                expected={(x,((a+increment)%p)*p+b) for x,(a,b) in enumerate(points)}
                self.assertEqual(observed,expected)
            if p==3:
                self.assertFalse(evaluate(rows,p)[1][0])


if __name__=='__main__':
    unittest.main()
