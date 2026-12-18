"""Exact tests of the 19-point example outside Lean."""
from itertools import product
import unittest
from test_reread_examples import nineteen, directions, check, cross


def turns(rows,e,f):
    # Direct finite interpretation of SharedContact, ContactPath,
    # PathMatch and PathTurn, including every witness and blank.
    axes=directions(rows)
    pts=range(len(rows))
    cells=list(product(pts,repeat=2))
    def shared(i,a,x,u):
        return u in axes[x] and any(axes[t]&rows[a]&rows[u] for t in rows[i]&rows[x])
    edges={(i,a):[(x,u) for x,u in cells if shared(i,a,x,u)] for i,a in cells}
    def path(a,x,u):
        return (all((x in b)==(u in b) for b in axes)
                and ((not rows[x] and not rows[u]) or
                     any((x,u) in edges[zb] for zb in edges[e,a])))
    paths={(a,x):[u for u in pts if path(a,x,u)] for a,x in cells}
    def match(u,q,p,x):
        return all((q in rows[i])==(x in rows[j]) for a in pts if a in paths[a,e]
                   for i in paths[a,u] for j in paths[a,p])
    probes=[(p,q) for p in rows[f] for q in rows[e] if not axes[p]&rows[q]]
    return [{u for u in pts if not axes[x]&rows[u] and all(match(u,q,p,x) for p,q in probes)}
            for x in pts]


def outputs(rows,e,f,d):
    axes=directions(rows)
    pts=range(len(rows))
    def same(i,x,y):
        return rows[x]&axes[i]==rows[y]&axes[i]
    # Expanding LocalAnchor, before quantifying over the joint contact d.
    return [{z for z in pts if same(f,x,z) and any(
        same(e,x,a) and same(d,a,b) and same(f,b,c) and same(d,u,c) and same(e,z,u)
        for a,b,c,u in product(axes[e],axes[f],rows[e],axes[e]))} for x in pts]


class Differences(unittest.TestCase):
    def test_displacements(self):
        r=nineteen()
        e=1
        flags,_,_,*_=check(r,e)
        self.assertEqual(flags,(True,True,True,True,True,True,False))
        axes=directions(r)
        perpendicular=[f for f in range(len(r)) if r[f] and not r[f]&axes[e]]
        self.assertEqual(perpendicular,[4,5,6])
        self.assertEqual([f for f in perpendicular if f in r[f]],[4])
        # Check the restricted last hypothesis in finish_small, including
        # every allowed f,d,k and every possible reported name.
        trials=0
        for f in perpendicular:
            self.assertTrue(r[e]&r[f])
            for d in r[e]&r[f]:
                self.assertTrue(all(outputs(r,e,f,d)))
                for i,_,u in cross(r,e,f,d):
                    if i!=e:
                        continue
                    for y in range(len(r)):
                        if r[y]&axes[f] or (r[y]&axes[e])!=(r[u]&axes[e]):
                            continue
                        for k in r[e]:
                            self.assertEqual(y in r[k],u in r[e])
                            trials+=1
        self.assertGreater(trials,0)

    def test_two_completions(self):
        r=nineteen()
        e=k=1
        f,d=4,7
        x,y,p,q,t,s=3,0,10,13,6,6
        axes=directions(r)
        _,pairs,_,*_=check(r,e)
        self.assertFalse(r[f]&axes[e])
        self.assertTrue({e,f}<=r[d])
        self.assertTrue({k,p,q}<=r[e])
        self.assertTrue({t,s}<=axes[f])
        for i,j in [(x,y),(p,t),(q,s)]:
            self.assertEqual(r[i]&axes[f],r[j]&axes[f])
        def cell(i,j):
            return tuple(j in r[h[i]] for h,_ in pairs)
        self.assertEqual(cell(d,t),cell(e,x))
        self.assertEqual(cell(d,p),cell(e,y))
        self.assertEqual(cell(d,s),cell(k,x))
        self.assertNotEqual(cell(k,y),cell(d,q))
        self.assertEqual(r[e]&r[f],{d})
        self.assertEqual(outputs(r,e,f,d)[x],{0,2})
        self.assertNotEqual(r[0]&axes[e],r[2]&axes[e])

    def test_turn(self):
        r=nineteen()
        result=turns(r,1,4)
        self.assertEqual(result[1],set())
        self.assertEqual([x for x,out in enumerate(result) if out],[0,4,5,6])


if __name__=='__main__':
    unittest.main()
