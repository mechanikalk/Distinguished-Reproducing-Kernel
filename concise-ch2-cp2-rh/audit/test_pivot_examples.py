"""Independent finite evaluations of the two tests in the unit criterion."""
import unittest
from itertools import product

from test_exact import finite
from test_reach_examples import inspect_table
from test_single_examples import clique_extension, small_tables


def evaluate(rows, e):
    pts=range(len(rows))
    axes,_,paths,*_=finite(rows)
    dirs=[{k for k in pts if i in axes[k]} for i in pts]
    live={i for i in pts if rows[i]}
    gaps={(x,y) for x,y in product(live,repeat=2) if not rows[x]&rows[y]}
    lost={(x,y,t) for x,y in gaps for t in rows[x]
          if not any(dirs[t] <= dirs[r] for r in rows[y])}
    def unique(path):
        return all(len({frozenset(rows[u]) for u in vs})<=1 for vs in path)
    unit={y:{a for a in pts if a in paths[a,e][y] and unique(paths[a,e])}
          for y in live if not rows[e]&rows[y]}
    return gaps,lost,unit,axes,paths


class UnitTests(unittest.TestCase):
    def test_static_rule(self):
        rows=clique_extension()
        gaps,lost,unit,axes,_=evaluate(rows,10)
        tests=inspect_table(rows,10)[0]
        self.assertTrue(all(tests[:5]+tests[6:]))
        self.assertEqual((len(gaps),unit),(18,{}))
        self.assertIn((1,2,11),lost)
        self.assertEqual(axes[11],{0,11})
        self.assertEqual(rows[1]&axes[11],{11})
        self.assertFalse(rows[2]&axes[11])

    def test_unit_step(self):
        # Q(x,y) iff dot(x,y)=1 in the prime field of order three.
        points=list(product(range(3),repeat=2))
        rows=[{j for j,(c,d) in enumerate(points) if (a*c+b*d)%3==1} for a,b in points]
        e=points.index((1,0))
        y=points.index((2,0))
        gaps,lost,unit,axes,paths=evaluate(rows,e)
        self.assertEqual((len(gaps),lost,unit),(8,set(),{y:set()}))
        self.assertEqual(axes[e],{0,e,y})
        tests,_,_,_,_,connected,covered,triples,checks=inspect_table(rows,e)
        self.assertEqual(tests,(True,True,True,True,True,False,True,True,True))
        self.assertTrue(connected and covered)
        self.assertEqual((triples,checks),(6,378))
        self.assertFalse(any(a in paths[a,e][y] for a in range(9)))
        rot=[points.index(((-b)%3,a)) for a,b in points]
        refl=[points.index((a,(-b)%3)) for a,b in points]
        neg=[points.index(((-a)%3,(-b)%3)) for a,b in points]
        def dot(i,j):
            a,b=points[i]
            c,d=points[j]
            return (a*c+b*d)%3
        self.assertEqual(rot[rot[e]],y)
        self.assertNotEqual(refl,list(range(9)))
        self.assertNotIn(rot[e],axes[e])
        for x in range(9):
            self.assertEqual(rot[rot[rot[rot[x]]]],x)
            self.assertEqual(rot[rot[x]],neg[x])
            self.assertEqual(refl[refl[x]],x)
            self.assertEqual(refl[rot[x]],neg[rot[refl[x]]])
            for t in range(9):
                self.assertEqual(dot(rot[x],rot[t]),dot(x,t))
                self.assertEqual(dot(refl[x],refl[t]),dot(x,t))
                self.assertEqual(dot(rot[x],t),(-dot(x,rot[t]))%3)
                self.assertEqual(dot(refl[x],t),dot(x,refl[t]))
            self.assertEqual({rot[j] for j in rows[x]},rows[rot[x]])
            self.assertEqual(paths[e,e][x],{x})
            self.assertEqual(paths[y,e][x],{rot[rot[x]]})

    def test_nonempty_unit_test(self):
        rows=[r&set(range(10)) for r in clique_extension()[:10]]
        gaps,lost,unit,_,_=evaluate(rows,1)
        self.assertEqual((len(gaps),lost,unit),(18,set(),{2:{3},3:{2}}))
        self.assertEqual(inspect_table(rows,1)[0],(True,True,True,True,True,True,True,False,True))

    def test_small_static_equivalence(self):
        count=0
        for n in range(2,6):
            for rows in small_tables(n):
                count+=1
                gaps,lost,_,axes,_=evaluate(rows,1)
                flat=all(axes[x]==axes[y] for x,y in gaps)
                transfer=all(rows[y]&axes[t] for x,y in gaps for t in rows[x])
                self.assertEqual(not lost,flat and transfer)
        self.assertEqual(count,2+8+64+1024)


if __name__=='__main__':
    unittest.main()
