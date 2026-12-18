"""Finite tests of the one-input condition, independent of the Lean replay."""
from itertools import product, combinations_with_replacement
import unittest

from test_exact import finite
from test_reach_examples import inspect_table
from test_report_examples import plane, mul
from test_live_inputs import triangle


def compare_local(rows):
    pts=range(len(rows))
    axes,_,paths,*_=finite(rows)
    live={k for k,r in enumerate(rows) if r}
    overlaps={frozenset(a&b) for a,b in product(axes,repeat=2)}
    gaps={(k,y) for k,y in product(live,repeat=2) if not rows[k]&rows[y]}

    def check(path):
        unique=all(rows[u]==rows[v] for vs in path for u,v in product(vs,repeat=2))
        single=all(not (rows[x]&r) or rows[u]&rows[v]&r
                   for x,vs in enumerate(path) for u,v in product(vs,repeat=2) for r in overlaps)
        shared=all(any(axes[i]<=axes[j] for j in rows[u]&rows[v])
                   for x,z in product(pts,repeat=2) for i in rows[x]&rows[z]
                   for u in path[x] for v in path[z])
        return unique,single,shared

    tested={(a,k):check(paths[a,k]) for k,y in gaps for a in pts if a in paths[a,k][y]}
    flags=[]
    for index in (-1,0,1,2):
        flags.append(all(any(a in paths[a,k][y] and (index==-1 or tested[a,k][index])
                             for a in pts) for k,y in gaps))
    return tuple(flags),len(gaps)


def small_tables(n):
    # Symmetric with a named blank. This makes the resolution test automatic.
    pairs=list(combinations_with_replacement(range(1,n),2))
    for mask in range(1<<len(pairs)):
        rows=[set() for _ in range(n)]
        for i,(x,y) in enumerate(pairs):
            if mask>>i & 1:
                rows[x].add(y)
                rows[y].add(x)
        yield rows


def clique_extension():
    # Three rays of three points, with a single blank.
    rows=[set()]+[{1+3*j+(-u-i*j)%3 for j in range(3)}
                 for i in range(3) for u in range(3)]
    # Every new vertex is in a clique, and sees at most one row per ray.
    for group in ((), (1,4), (2,7), (3,8), (5,9), (6,)):
        for x in group:
            rows[x].add(len(rows))
        rows.append(set(range(10,16))|set(group))
    return rows


class SingleInputChecks(unittest.TestCase):
    def test_vacuity(self):
        rows=triangle()
        self.assertEqual(compare_local(rows),((True,True,True,True),0))
        self.assertEqual(inspect_table(rows,1)[0],(True,False,True,True,True,True,True,True,True))

    def test_no_step(self):
        rows=[set(),{1,2,3},{1,2,4},{1,3,5},{2,5},{3,4}]
        self.assertEqual(compare_local(rows),((False,False,False,False),2))
        self.assertEqual(inspect_table(rows,1)[0],(True,True,True,True,True,False,True,True,True))

    def test_unique_partial_outputs_do_not_suffice(self):
        rows=clique_extension()
        self.assertEqual(compare_local(rows),((True,True,False,False),18))
        tests,possible,passing,gaps,_,connected,covered,triples,count=inspect_table(rows,10)
        self.assertEqual(tests,(True,True,True,True,True,False,True,True,True))
        self.assertEqual((gaps,triples,count),(18,54,3504))
        self.assertTrue(connected and not covered)
        self.assertEqual(len(set(map(frozenset,rows))),16)
        self.assertEqual(len(possible),18)
        self.assertTrue(all(len(a)==1 for a in possible.values()))
        self.assertFalse(any(passing.values()))
        self.assertEqual(possible[1,2],{3})
        axes,_,paths,*_=finite(rows)
        self.assertEqual(axes[11],{0,11})
        self.assertEqual(axes[10],{0,10})
        self.assertEqual(rows[1]&axes[11],{11})
        self.assertFalse(rows[2]&axes[11])
        self.assertEqual(paths[3,1],[{0},{2},{3},{1},{5},{6},{4},{8},{9},{7}]+[set() for _ in range(6)])
        for (k,y),marks in possible.items():
            a,=marks
            p=paths[a,k]
            self.assertTrue(all(len(p[x])==1 for x in range(10)))
            self.assertFalse(any(p[10:]))
            self.assertEqual(p[y],{a})

    def test_boxed_and_common(self):
        grid=clique_extension()[:10]
        rows=[r&set(range(10)) for r in grid]
        self.assertEqual(compare_local(rows),((True,True,True,True),18))
        self.assertEqual(inspect_table(rows,1)[0],(True,True,True,True,True,True,True,False,True))
        _,rows=plane(True)
        self.assertEqual(compare_local(rows),((True,True,True,True),30))
        self.assertEqual(inspect_table(rows,4)[0],(True,True,True,False,True,True,True,True,True))

    def test_symmetry(self):
        points=list(product(range(4),repeat=2))
        rows=[{j for j,(c,d) in enumerate(points)
               if (mul(x,mul(c,c))^mul(2,mul(y,mul(d,d))))==1} for x,y in points]
        self.assertEqual(compare_local(rows),((True,True,True,True),30))
        self.assertIn(2,rows[1])
        self.assertNotIn(1,rows[2])
        self.assertEqual(inspect_table(rows,4)[0],(True,True,False,True,True,True,True,True,True))

    def test_small(self):
        totals=[]
        for n in range(2,6):
            seen=nonempty=0
            for rows in small_tables(n):
                seen+=1
                (step,unique,single,shared),gaps=compare_local(rows)
                self.assertEqual(single,shared)
                if gaps:
                    nonempty+=1
                    self.assertFalse(step or unique)
            totals.append((seen,nonempty))
        self.assertEqual(totals,[(2,0),(8,2),(64,28),(1024,596)])


if __name__=='__main__':
    unittest.main()
