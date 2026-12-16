"""Exact, small tests of the local perpendicular condition and the corner argument."""
from itertools import product
from examples import O, E, I, add, check, inverse, mul, neg, scale, star, sub
from col_examples import pairs


def incidence_test():
    """Use all paired placements and bilateral slices on the nine-point plane."""
    coords = list(product(range(3),repeat=2))
    pts = range(len(coords))
    live = range(1,len(coords))
    def dot(i,j):
        (a,b),(c,d) = coords[i],coords[j]
        return (a*c+b*d)%3
    def contact(i,j):
        return dot(i,j) == 2
    def along(i,j):
        (a,b),(c,d) = coords[i],coords[j]
        return (a*d-b*c)%3 == 0
    def plus(i,j):
        (a,b),(c,d) = coords[i],coords[j]
        return coords.index(((a+c)%3,(b+d)%3))
    q = tuple(sum(1<<j for j in pts if contact(i,j)) for i in pts)
    # Enumerate by choosing a contact slice at every input. No map
    # on columns, determinant, or commutation equation is used here.
    choices = [[row for row in q if all(not (row & (1<<j)) for j in pts if along(i,j))]
               for i in pts]
    accepted = []
    for rows in product(*choices):
        cols = [sum(1<<i for i in pts if rows[i] & (1<<j)) for j in pts]
        if all(c in q for c in cols):
            accepted.append(rows)
    check(len(accepted) == 3 and len(set(accepted)) == 3)
    motions = []
    for h,g in pairs(q):
        check(all(bin(m[i]).count('1') == 1 for i in pts for m in (h,g)))
        motions.append(tuple(h[i].bit_length()-1 for i in pts))
    check(len(motions) == 2)
    # This reflection preserves Q and exchanges the reference axes.
    # It fails the perpendicular test away from those axes.
    swap = tuple(coords.index((b,a)) for a,b in coords)
    check(all(contact(i,j) == contact(swap[i],swap[j]) for i,j in product(pts,repeat=2)))
    check(swap[1] == 3 and dot(1,3) == 0 and contact(4,swap[4]))
    swaps = lifted = corners = 0
    for e in live:
        n = next(i for i in live if plus(e,i) == 0)
        # Test the forbidden joint placement even before using roots.
        for b,h in product(live,motions):
            if not dot(e,b):
                corners += 1
                check(not (contact(h[n],e) and contact(h[b],b)))
        for rows,h,y in product(accepted,motions,pts):
            z = next(i for i in pts if plus(e,i) == y)
            def S(a,b):
                return bool(rows[a] & (1<<b))
            check(S(h[e],y) == S(h[e],z) == S(h[y],z) == S(h[y],n) == S(e,h[y]))
            swaps += 1
            if not S(e,y):
                continue
            for p in motions:
                t = h.index(p.index(y))
                a,b = p[h[e]],h[p[e]]
                check(S(a,t) and S(b,t))
                col = sum(1<<i for i in pts if S(i,t))
                check(col in q and along(a,b) and a == b)
                lifted += 1
    check((swaps,lifted,corners) == (432,192,32),swaps,lifted,corners)
    print('F3: one-pair reflection fails globally,',swaps,'slide chains,',
          lifted,'occupied lifts and',corners,'corner exclusions.')


def gaussian_test():
    """Actual non-real roots. The finite table above need not have them."""
    def pair(x,y):
        return add(mul(x[0],star(y[0])),mul(x[1],star(y[1])))
    def contact(x,y):
        return pair(x,y) == neg(E)
    def turn(x):
        return (star(x[1]),neg(star(x[0])))
    def area(x,y):
        return sub(mul(x[0],y[1]),mul(x[1],y[0]))
    samples = 0
    # Vary the direction, transverse phase and relative axis scale.
    alphabet = (O,E,I,(1,1),(-2,1))
    for e in product(alphabet,repeat=2):
        if e == (O,O):
            continue
        n = scale(neg(E),e)
        ratio = inverse(pair(e,e))
        def A(x):
            return scale(ratio,x)
        for phase,size,sign in product((E,I,neg(E),neg(I)),(1,2,3),(I,neg(I))):
            f = scale(mul((size,0),phase),turn(e))
            check(pair(e,f) == O and turn(turn(e)) == n)
            u = scale(neg(inverse((size*size,0))),f)
            root = mul(sign,inverse((size,0)))
            b = scale(root,f)
            check(scale(root,b) == u and contact(A(n),e) and contact(A(u),f))
            check(A(b) == scale(root,A(f)))
            check(contact(scale(root,A(b)),f) and contact(A(b),scale(star(root),f)))
            check(not contact(A(b),b) and scale(star(root),e) != scale(root,e))
            check(area(scale(root,e),f) == area(e,b) != O)
            samples += 1
    check(samples == 576)
    print('Gaussian rationals:',samples,'normalized targets and distinct adjoint placements.')


def mixed_test():
    """Test the six placements in two restricted action families, not full planes.

    Use the symmetric comparison x*y = 1 and the paired actions of a
    group by left multiplication and inverse right multiplication.
    A shared partner column pins the first action in this family.
    """
    def examine(group,unit,times):
        inv = {a:next(b for b in group if times(a,b) == unit) for a in group}
        steps = {(v,x):set() for v,x in product(group,repeat=2)}
        for g in group:
            for x,y in product(group,repeat=2):
                u,v = times(g,x),times(y,inv[g])
                check((times(x,y) == unit) == (times(u,v) == unit))
                if v == unit:
                    steps[y,x].add(u)
        paths = {a:[] for a in group}
        for v in group:
            for u in steps[v,unit]:
                for a in steps[v,u]:
                    paths[a].append((v,u))
        check(all(len(p) == 1 for p in paths.values()))
        count = 0
        for a,b in product(group,repeat=2):
            corners = {t for v,u in paths[a] for q,p in paths[b]
                       for t in steps[v,p] & steps[q,u]}
            check(bool(corners) == (times(a,b) == times(b,a)))
            count += bool(corners)
        return count

    cyclic = examine(range(21),0,lambda a,b: (a+b)%21)
    # Composition of maps t -> a*t + x over the field of seven elements.
    group = tuple(product((1,2,4),range(7)))
    def affine(g,h):
        (a,x),(b,y) = g,h
        return a*b%7,(x+a*y)%7
    nonabelian = examine(group,(1,0),affine)
    check((cyclic,nonabelian) == (441,105),cyclic,nonabelian)
    print('Two restricted action families, 21/21 single targets in both.',
          'Mixed corners:',cyclic,'and',nonabelian,'out of 441.')


if __name__ == '__main__':
    incidence_test()
    gaussian_test()
    mixed_test()
