"""Finite cell return and direction tests outside Lean."""
from itertools import permutations, product
import unittest
from test_live_inputs import small
from test_single_examples import clique_extension


def directions(rows):
    return [{x for x,r in enumerate(rows) if r==s or not r&s} for s in rows]


def point(rows):
    axes=directions(rows)
    # The output cell has row x, column k, even for nonsymmetric input.
    return [{k for k,axis in enumerate(axes) if x in axis and r&axis==rows[k]&axis}
            for x,r in enumerate(rows)]


def changes(rows,axes):
    # In a symmetric table with distinct rows, a paired relation is a
    # permutation. Two images of one point agree against every column
    # since the other component is onto. The image of every column is
    # then forced by the first permutation.
    pts=range(len(rows))
    names={frozenset(r):i for i,r in enumerate(rows)}
    assert len(names)==len(rows)
    assert all((j in rows[i])==(i in rows[j]) for i,j in product(pts,repeat=2))
    groups={}
    for x in pts:
        groups.setdefault(tuple(x in d for d in axes),[]).append(x)
    def allowed(H):
        return all((x in d)==(H[x] in d) for x in pts for d in axes)
    for images in product(*(permutations(g) for g in groups.values())):
        H=[None]*len(rows)
        for g,ys in zip(groups.values(),images):
            for x,y in zip(g,ys):
                H[x]=y
        G=tuple(names.get(frozenset(H[i] for i in r)) for r in rows)
        if None in G or not allowed(G):
            continue
        assert allowed(H) and set(G)==set(pts)
        assert all((y in rows[x])==(G[y] in rows[H[x]]) for x,y in product(pts,repeat=2))
        yield tuple(H),G


def check(rows,e):
    pts=range(len(rows))
    axes=directions(rows)
    pairs=list(changes(rows,axes))
    assert pairs
    live=[i for i in pts if rows[i]]
    cells=list(product(pts,repeat=2))
    sig={(x,y):tuple(y in rows[H[x]] for H,_ in pairs) for x,y in cells}
    labels={c:{a for a in axes[e] if sig[c]==sig[e,a]} for c in cells}
    K={c:{a for a in labels[c] if not rows[a] or any(sig[c])} for c in cells}
    opp={(u,v) for p,q in cells for u in K[p,q] for v in K[q,p]}
    failures={(x,y) for x,y in cells if not any(
        ((x in rows[y])==(e in K[v,u])) and labels[x,y]==K[v,u] for u,v in opp)}
    local={(k,x,t) for k in rows[e] for x in live if not axes[k]&rows[x]
           for t in axes[x]&rows[k]}
    fixed=point(point(rows))==point(rows)
    swap=all(K[a,y]==K[b,x] for a,b in cells for x in K[a,e] for y in K[b,e])
    invariant=all(K[x,y]==K[H[x],G[y]] for H,G in pairs for x,y in cells)
    split=any(not rows[x]&rows[y] for x,y in product(live,repeat=2))
    (*_,common,law),triples,checks=small(rows,e)
    read=all((K[k,x]==K[k,y])==(rows[x]&axes[k]==rows[y]&axes[k])
             for k in live for x,y in cells)
    flags=(not failures,fixed,not local,swap,split,common,law)
    if not failures:
        assert read==(not local)
        assert swap==invariant
        assert all(any(all(A[A[x]]==H[x] and B[B[x]]==G[x] for x in pts)
                       for A,B in pairs) for H,G in pairs)
    return flags,pairs,K,local,failures,opp,(triples,checks)


def nineteen():
    # Each of six rays has three live points indexed by Z/3. Missing
    # entries mean no contact between the two rays.
    m=[[0,None,0,0,0,1],[None,0,0,2,2,2],[0,0,0,None,1,0],
       [0,2,None,0,2,2],[0,2,1,2,0,None],[1,2,0,2,None,0]]
    return [set()]+[{1+3*j+(-s-m[i][j])%3 for j in range(6) if m[i][j] is not None}
                    for i in range(6) for s in range(3)]


def cross(rows,e,f,k):
    axes=directions(rows)
    def agree(i,x,y):
        return rows[x]&axes[i]==rows[y]&axes[i]
    return {(a,b,z) for t in axes[f] for x in range(len(rows)) if agree(f,x,t)
            for a,b,z in product(axes[e],repeat=3)
            if agree(k,t,b) and agree(e,x,a) and agree(k,x,z)}


class ReturnChecks(unittest.TestCase):
    def test_reciprocity(self):
        rows=[set(),{1,2,3},{1,2,4},{1,3,5},{2,5},{3,4}]
        flags,pairs,K,local,_,_,counts=check(rows,1)
        self.assertEqual(flags,(True,True,False,True,True,True,True))
        self.assertEqual(len(pairs),1)
        self.assertIn((2,5,4),local)
        self.assertEqual(K[5,2],K[5,0])
        self.assertNotEqual(rows[2]&directions(rows)[5],rows[0]&directions(rows)[5])
        self.assertEqual(counts,(6,120))

    def test_cell_return(self):
        pts=list(product(range(3),repeat=2))
        rows=[{j for j,(c,d) in enumerate(pts) if (a*c+b*d)%3==1} for a,b in pts]
        flags,pairs,K,_,fail,opp,counts=check(rows,3)
        self.assertEqual(flags,(False,True,True,True,True,True,True))
        self.assertEqual(len(pairs),2)
        self.assertEqual(K[3,6],{6})
        self.assertEqual({a for u,v in opp for a in K[v,u]},{0,3})
        self.assertIn((3,6),fail)
        self.assertEqual(counts,(6,378))

    def test_common_reading(self):
        rows=[r&set(range(10)) for r in clique_extension()[:10]]
        flags,pairs,K,_,_,opp,_=check(rows,1)
        self.assertEqual(flags,(True,True,True,True,True,False,True))
        self.assertEqual(len(pairs),3)
        self.assertEqual({a for u,v in opp for a in K[v,u]},{0,1,2,3})

    def test_fixed(self):
        # Bilinear form on F4^2 with no conjugation.
        def mul(a,b):
            return 0 if not (a and b) else (a+b-2)%3+1
        pts=list(product(range(4),repeat=2))
        rows=[{j for j,(c,d) in enumerate(pts) if (mul(a,c)^mul(b,d))==1} for a,b in pts]
        flags,pairs,K,_,_,_,counts=check(rows,4)
        self.assertEqual(flags,(True,False,True,True,True,True,True))
        self.assertEqual(len(pairs),3)
        self.assertEqual(K[5,5],{0})
        self.assertTrue(rows[5])
        self.assertIn(5,point(rows)[0])
        self.assertNotIn(5,point(point(rows))[0])
        self.assertEqual(counts,(12,2496))

    def test_composition(self):
        rows=nineteen()
        flags,pairs,K,_,_,_,counts=check(rows,1)
        self.assertEqual(flags,(True,True,True,True,True,True,False))
        self.assertEqual(len(pairs),3)
        self.assertEqual(counts,(20,7676))
        k=e=1
        f,d=4,7
        self.assertFalse(rows[f]&directions(rows)[e])
        self.assertIn(d,rows[e]&rows[f])
        self.assertIn(k,rows[e])
        D=cross(rows,e,f,d)
        R=cross(rows,e,f,k)
        a,b,z,u,v=3,0,3,0,2
        self.assertIn((a,b,z),R)
        self.assertIn((e,a,u),D)
        self.assertIn((e,z,v),D)
        self.assertNotIn((u,b,v),R)

    def test_order_at_quaternion_units(self):
        # Check the local witness only. The infinite model argument is in
        # REREAD-EXAMPLES.md and is not a consequence of this finite test.
        def conj(q):
            a,b,c,d=q
            return (a,-b,-c,-d)
        def mul(q,r):
            a,b,c,d=q
            e,f,g,h=r
            return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,
                    a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
        def K(a,b):
            return mul(b,conj(a))
        e,i,j,k=((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
        x,y=K(i,e),K(j,e)
        self.assertEqual(K(i,y),conj(k))
        self.assertEqual(K(j,x),k)
        self.assertNotEqual(K(i,y),K(j,x))
        self.assertEqual(K(e,e),K(i,i))
        self.assertEqual(K(mul(i,e),mul(i,j)),conj(K(e,j)))

    def test_disjointness(self):
        rows=[set(),{1,2,3},{1,2,3,4},{1,2,3,5},{2,4,5},{3,4,5}]
        flags,*_=check(rows,1)
        self.assertEqual(flags,(True,True,True,True,False,True,True))


if __name__=='__main__':
    unittest.main()
