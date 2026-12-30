"""Finite witness construction, using four-bit polynomial codes modulo a^4+a+1."""
from itertools import product

def mul(a,b):
    out=0
    while b:
        if b&1: out^=a
        a<<=1
        if a&16: a^=19
        b>>=1
    return out

def square(a): return mul(a,a)
def star(a): return square(square(a))
def h(x,y): return mul(x[0],star(y[0]))^mul(x[1],star(y[1]))
def plus(x,y): return x[0]^y[0],x[1]^y[1]
def scale(a,x): return mul(a,x[0]),mul(a,x[1])

K=range(16)
X=list(product(K,repeat=2))
O,E=(0,0),(1,0)
Q={x:{y for y in X if h(x,y)==1} for x in X}
unit=[x for x in X if x in Q[x]]
assert {square(a) for a in K}==set(K)
assert all({mul(a,b) for b in K} == set(K) for a in K if a)
assert all(star(star(a))==a for a in K)
assert all((x in Q[y])==(y in Q[x]) for x,y in product(X,repeat=2))
assert len({frozenset(r) for r in Q.values()})==len(X)
axis={x:({scale(a,x) for a in K} if x!=O else set(X)) for x in X}
for k in X:
    assert axis[k]=={y for y in X if Q[k]==Q[y] or Q[k].isdisjoint(Q[y])}
    if k==O: continue
    assert all(bool(Q[r]&axis[k])==(h(r,k)!=0) for r in X)
    # Two readings agree on this direction exactly when h(-,k) agrees.
    assert len({h(r,k) for r in X})==16
    assert len({frozenset(Q[r]&axis[k]) for r in X})==16
    assert len({(h(r,k),frozenset(Q[r]&axis[k])) for r in X})==16

def edge(r,s,a,b,e,f,k):
    return (e in Q[e] and Q[f] and not Q[f]&axis[e]
            and bool(Q[k]&axis[e]) and Q[r]&axis[f]==Q[s]&axis[f]
            and a in axis[e] and b in axis[e]
            and Q[r]&axis[k]==Q[a]&axis[k] and Q[s]&axis[k]==Q[b]&axis[k])

def orthogonal(v):
    return star(v[1]),star(v[0])

def cert(r,s):
    v=plus(r,s)
    e=next(z for z in unit if v in axis[z])
    f=orthogonal(e)
    if s not in axis[e]:
        assert edge(r,s,v,O,e,f,orthogonal(s))
    else:
        w=f
        assert edge(plus(w,v),w,r,s,e,f,orthogonal(plus(w,s)))
        assert edge(plus(w,v),w,v,O,e,f,orthogonal(w))

# All links preserve differences by the perpendicular and active conditions.
# The tests below produce positive witnesses. The preservation argument excludes
# false positives. All same-view tables are scalar, by the two-row proof.
for F,J in [((2,4),(1,5)),((11,4),(1,13))]:
    names=[E,O,F,J]
    assert [[int(y in Q[x]) for y in names] for x in names]==[
        [1,0,0,1],[0,0,0,0],[0,0,1,1],[1,0,1,0]]
    for r,s in product(names,repeat=2):
        cert(r,s)
    assert (plus(E,F) in Q[plus(E,F)]) == (F==(2,4))
    assert plus(F,J)!=E
    print('E F J', E,F,J, 'self yes for E+F', plus(E,F) in Q[plus(E,F)],
          'F+J equals E', plus(F,J)==E)


# A concrete block to first return on the full candidate. Differences on
# an isotropic line cannot belong to any axis with a self-yes representative.
w=(1,1)
assert w!=O and h(w,w)==0 and Q[w]
assert all(w not in axis[e] for e in unit)
print('Verified the four-name restrictions, all old projection paths, and an obstruction on a new row.')
