"""Independent exact examples for the signed homogeneous identities."""
from itertools import product
from collections import Counter
from fractions import Fraction

# Gaussian integers. The affine and reciprocal tests also use rational components.
O = (0,0)
E = (1,0)
I = (0,1)
def neg(z): return (-z[0],-z[1])
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def sub(a,b): return (a[0]-b[0],a[1]-b[1])
def star(z): return z[0],-z[1]
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[1]*b[0]+a[0]*b[1])
def norm(z): return z[0]*z[0]+z[1]*z[1]
def inverse(z):
    if z==O: return O
    n = norm(z)
    return Fraction(z[0],n),Fraction(-z[1],n)
def cube(z): return mul(mul(z,z),z)
def scale(a,x): return tuple(mul(a,u) for u in x)
def signed(z,s): return z if s==1 else neg(z)
def form(x,y,s):
    u = mul(x[0],star(y[0]))
    v = add(mul(x[1],star(y[1])),mul(x[2],star(y[2])))
    return add(u,signed(v,s))
def diagonal(x,s):
    return norm(x[0]) + s*(norm(x[1])+norm(x[2]))
def wedge(x,y):
    return tuple(sub(mul(x[i],y[j]),mul(x[j],y[i])) for i,j in ((1,2),(2,0),(0,1)))
def det(x,y,z):
    # Leibniz formula independent of the computed minors.
    out = O
    for i,j,k in ((0,1,2),(1,2,0),(2,0,1)):
        out = add(out,mul(mul(x[i],y[j]),z[k]))
        out = sub(out,mul(mul(x[k],y[j]),z[i]))
    return out
def proportional(x,y):
    # Select the first nonzero component and check the scaled equations.
    for a,b in zip(x,y):
        if a!=O:
            return scale(b,x)==scale(a,y)
    return True
def check(ok,*evidence):
    if not ok:
        raise ValueError(evidence)

def measurements():
    alphabet = (O,E,I,neg(E),neg(I))
    triples = list(product(alphabet,repeat=3))
    zero = (O,O,O)
    probe = ((1,2),(-2,1),(3,-1))
    l,m = (1,1),(-1,2)
    c = Counter()
    for x,y in product(triples,repeat=2):
        minors = wedge(x,y)
        dep = proportional(x,y)
        check((minors==zero)==dep, 'minor dependence',x,y)
        c['dependent' if dep else 'independent'] += 1
        vol = det(x,y,probe)
        left,right = scale(l,x),scale(m,y)
        for sign in (1,-1):
            pole = (star(minors[0]),signed(star(minors[1]),sign),signed(star(minors[2]),sign))
            check((pole==zero)==dep and form(x,pole,sign)==form(y,pole,sign)==O,
                  'incidence',x,y,sign)
            check(form(probe,pole,sign)==vol,'orientation',x,y,sign)
            a,b = diagonal(x,sign),diagonal(y,sign)
            h = form(x,y,sign)
            check(form(y,x,sign)==star(h),'adjoint',x,y,sign)
            check(form(x,x,sign)==(a,0),'diagonal',x,sign)
            if sign==1:
                check((a==0)==(x==zero),'anisotropy',x)
                check((diagonal(pole,sign)==0)==dep,'compact pole',x,y)
            num,den = norm(h),a*b
            check(diagonal(pole,sign)==den-num,'Gram determinant',x,y,sign)
            n2 = norm(form(left,right,sign))
            d2 = diagonal(left,sign)*diagonal(right,sign)
            check((n2,d2)==(10*num,10*den),'rescale',x,y,sign)
            if b!=0:
                # Compute projections independently, clearing h(y,y).
                removed = scale(h,y)
                residual = tuple(sub(u,v) for u,v in zip(scale((b,0),x),removed))
                check(form(residual,y,sign)==O,'projection',x,y,sign)
                check(form(residual,removed,sign)==O,'orthogonality',x,y,sign)
                check(diagonal(removed,sign)==num*b,'removed norm',x,y,sign)
                check(diagonal(residual,sign)==b*(den-num),'residual norm',x,y,sign)
                check(form(x,residual,sign)==(den-num,0),'mixed norm',x,y,sign)
                if a==0: c['null input with projection'] += 1
            if den==0:
                c['excluded'] += 1
                continue
            c['normalized'] += 1
            spread = Fraction(num,den)
            quadrance = 1-spread
            check((spread==0)==(h==O)==(quadrance==1),'incidence test',x,y,sign)
            check(Fraction(n2,d2)==spread,'projective',x,y,sign)
            check(Fraction(diagonal(removed,sign),a*b*b)==spread,'discarded',x,y,sign)
            check(Fraction(diagonal(residual,sign),a*b*b)==quadrance,'retained',x,y,sign)
            if diagonal(residual,sign)!=0:
                alt = Fraction(norm(form(x,residual,sign)),a*diagonal(residual,sign))
                check((1-alt,alt)==(spread,quadrance),'projection exchange',x,y,sign)
                c['exchanges'] += 1
    check(c['normalized']+c['excluded']==2*len(triples)**2,'coverage')
    return c

def affine():
    alphabet = (O,E,I,neg(E),neg(I),(Fraction(1,2),0),(0,Fraction(-1,2)),(1,1))
    plane = list(product(alphabet, repeat=2))
    c = Counter()
    for x,y in product(plane,repeat=2):
        a,b = (E,*x),(E,*y)
        h = add(mul(x[0],star(y[0])),mul(x[1],star(y[1])))
        pos,minus = form(a,b,1),form(a,b,-1)
        K,L = cube(add(E,h)),inverse(cube(sub(E,h)))
        check(K==cube(pos) and L==inverse(cube(minus)),'affine factors',x,y)
        check((K==O)==(pos==O) and (L==O)==(minus==O) and (K,L)!=(O,O),'zeros',x,y)
        check((mul(pos,inverse(minus))==O)==(pos==O or minus==O),'division',x,y)
        if L!=O: check(mul(L,cube(minus))==E,'inverse',x,y)
        if K==O: c['compact zeros'] += 1
        if L==O: c['partner poles'] += 1
        inside = norm(x[0])+norm(x[1])<1
        check(inside==(diagonal(a,-1)>0),'ball',x)
        if inside and diagonal(b,-1)>0:
            c['interior pairs'] += 1
            check(L!=O and K!=O,'ball regularity',x,y)
        c['affine'] += 1
    check(all(c[label]>0 for label in ('compact zeros','partner poles','interior pairs')),'coverage')
    return c

if __name__=='__main__':
    print(dict(measurements()))
    print(dict(affine()))

