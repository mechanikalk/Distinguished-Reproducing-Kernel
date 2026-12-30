"""Independent exact tests over Gaussian rationals, including repeated eigenvalues."""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
import unittest


@dataclass(frozen=True)
class Z:
    x: F=F(0)
    y: F=F(0)

    def __add__(self,r):
        return Z(self.x+r.x,self.y+r.y)

    def __mul__(self,r):
        return Z(self.x*r.x-self.y*r.y,self.x*r.y+self.y*r.x)

    def star(self):
        return Z(self.x,-self.y)


zero=Z()
one=Z(1)
minus=Z(-1)
phase=Z(0,1)


def pair(a,b):
    return sum((x*y.star() for x,y in zip(a,b,strict=True)),zero)


def vector(c,v):
    return [c*x for x in v]


def action(N,u):
    return [sum((x*y for x,y in zip(row,u,strict=True)),zero) for row in N]


def form(a,b,compact):
    return pair(a,b) if compact else pair([minus*a[0],*a[1:]],b)


def matrix(Y,compact):
    return [[form(a,b,compact) for b in Y] for a in Y]


def lift(Y,u):
    return [sum((c.star()*row[k] for c,row in zip(u,Y,strict=True)),zero) for k in range(3)]


def det(N):
    value=zero
    for p in permutations(range(len(N))):
        odd=sum(i>j for k,i in enumerate(p) for j in p[k+1:])%2
        value+=prod((row[p[i]] for i,row in enumerate(N)),start=minus if odd else one)
    return value


class GramExamples(unittest.TestCase):
    def check_packet(self,Y,compact,values,eigenvectors):
        # Diagonal unitary changes keep multiplicity but detect a transposition.
        phases=[one,phase,minus,phase*minus]
        Y=[vector(z,y) for z,y in zip(phases,Y,strict=True)]
        N=matrix(Y,compact)
        self.assertEqual(det(N),zero)
        self.assertTrue(any(z.y for row in N for z in row))
        for i in range(4):
            self.assertEqual(N[i][i],one if compact else minus)
            for j in range(4):
                self.assertEqual(N[i][j],N[j][i].star())
        previous=[]
        for val,u in zip(values,eigenvectors,strict=True):
            x=[z*Z(a) for z,a in zip(phases,u,strict=True)]
            self.assertEqual(action(N,x),vector(Z(val),x))
            self.assertGreater(pair(x,x).x,0)
            for v in previous:
                self.assertEqual(pair(x,v),zero)
            previous.append(x)
        for u in product([zero,one,phase],repeat=4):
            v=[phase,one,minus,phase*minus]
            out=action(N,u)
            A=lift(Y,u)
            B=lift(Y,v)
            self.assertEqual(out,[form(y,A,compact) for y in Y])
            self.assertEqual(pair(out,v),form(B,A,compact))
            self.assertEqual(pair(out,v),pair(u,action(N,v)))
            self.assertEqual(pair(out,u).y,0)
            if compact:
                self.assertGreaterEqual(pair(out,u).x,0)

    def test_compact(self):
        self.check_packet([[one,zero,zero],[zero,one,zero],[zero,zero,one],[one,zero,zero]],
                          True,[2,1,1,0],[[1,0,0,1],[0,1,0,0],[0,0,1,0],[1,0,0,-1]])

    def test_interior(self):
        a,b=Z(F(5,3)),Z(F(4,3))
        self.check_packet([[a,b,zero],[a,minus*b,zero],[a,zero,b],[a,zero,minus*b]],
                          False,[F(-100,9),F(32,9),F(32,9),0],
                          [[1,1,1,1],[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])

    def test_cubes_have_different_rank(self):
        # Four unit representatives on a rational circle. The determinant
        # after cubing the individual entries is strictly positive.
        Y=[[Z(F(1-t*t,1+t*t)),Z(F(2*t,1+t*t)),zero] for t in range(4)]
        N=matrix(Y,True)
        cube=[[x*x*x for x in row] for row in N]
        self.assertEqual(det(N),zero)
        self.assertGreater(det(cube).x,0)

    def test_empty(self):
        self.assertEqual(action([],[]),[])
        self.assertEqual(lift([],[]),[zero,zero,zero])
        self.assertEqual(pair([],[]),zero)


if __name__=='__main__':
    unittest.main()
