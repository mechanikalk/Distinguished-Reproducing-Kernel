"""Small exact checks of the orientation of duals and the scope of locality."""
from itertools import product,combinations
import unittest

ZERO=(0,0)
ONE=(1,0)
UNIT=(0,1)


def star(x):
    return (x[0],-x[1])


def mul(x,y):
    a,b=x
    c,d=y
    return (a*c-b*d,a*d+b*c)


def dot(x,y):
    terms=[mul(a,b) for a,b in zip(x,y)]
    return tuple(sum(t[k] for t in terms) for k in range(2))


def matmul(x,y):
    cols=list(zip(*y))
    return [[dot(a,b) for b in cols] for a in x]


def adjoint(x):
    return [[star(a) for a in row] for row in zip(*x)]


def gram(x,y,s):
    weighted=[[r[0],mul((s,0),r[1]),mul((s,0),r[2])] for r in x]
    return matmul(weighted,adjoint(y))


def subproducts(weights):
    return [sum(s)%6 for n in range(len(weights)+1) for s in combinations(weights,n)]


class PacketExamples(unittest.TestCase):
    def test_both_signs(self):
        z=[[ONE,ONE,ZERO],[ZERO,ONE,ZERO],[UNIT,ZERO,ONE]]
        eye=[[ONE if i==j else ZERO for j in range(3)] for i in range(3)]
        for s in (1,-1):
            d=[[ONE,ZERO,(0,s)],[(-1,0),(s,0),(0,-s)],[ZERO,ZERO,(s,0)]]
            a=gram(z,z,s)
            b=gram(d,d,s)
            self.assertEqual(gram(z,d,s),eye)
            self.assertEqual(gram(d,z,s),eye)
            self.assertEqual(matmul(a,b),eye)
            self.assertEqual(matmul(b,a),eye)
            self.assertEqual(matmul(adjoint(b),z),d)
            self.assertNotEqual(matmul(list(zip(*b)),z),d)
            self.assertEqual(a[0][0],(1+s,0))

    def test_isotropic_singleton(self):
        z=[[ONE,ONE,ZERO]]
        self.assertEqual(gram(z,z,-1),[[ZERO]])
        self.assertNotEqual(z[0],[ZERO]*3)

    def test_subpacket_rule(self):
        for n in range(5):
            for weights in product(range(6),repeat=n):
                self.assertEqual(all(v==0 for v in subproducts(weights)),all(w==0 for w in weights))
                if sum(weights)%6==0:
                    for i in range(n+1):
                        self.assertEqual(sum(weights[:i])%6==0,sum(weights[i:])%6==0)
        self.assertEqual(subproducts((1,-1)),[0,1,5,0])

    def test_rephasing_changes_entries(self):
        g=[[ONE,UNIT],[star(UNIT),ONE]]
        p=[ONE,UNIT]
        moved=[[mul(mul(p[i],g[i][j]),star(p[j])) for j in range(2)] for i in range(2)]
        self.assertNotEqual(g,moved)
        for i in range(2):
            self.assertEqual(matmul(g,adjoint(g))[i][i],matmul(moved,adjoint(moved))[i][i])
        for i,j,k in product(range(2),repeat=3):
            def loop(a):
                return mul(mul(a[i][j],a[j][k]),a[k][i])
            self.assertEqual(loop(g),loop(moved))


if __name__=='__main__':
    unittest.main()
