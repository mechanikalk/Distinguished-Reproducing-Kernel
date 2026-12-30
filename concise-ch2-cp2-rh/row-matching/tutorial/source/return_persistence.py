"""Check what happens to old tests as the E,O,F,J table grows.
Run with python3 -B source/return_persistence.py. No third-party packages.
"""
from itertools import combinations_with_replacement, permutations, product
from seed_return import code, directions, links, first_return, second_return, tables

E,O,F,J,P,T = range(6)
BASE = tuple(map(frozenset, ({E,J}, {}, {F,J}, {E,F})))
OLD = tuple(product(range(4), repeat=3))
FIRST = set(product(range(2), repeat=3))


def add(q, hits):
    """Add one name with yeses at hits, keeping the table symmetric."""
    n = len(q)
    return tuple(row | {n} if i in hits else row for i,row in enumerate(q)) + (frozenset(hits),)


def test(q):
    axes = directions(q)
    link = links(q,axes)
    returned = first_return(q,link)
    failures = {u for u in OLD if returned[u] != (u[2] in q[u[1]])}
    return axes, link, failures


def extensions(n):
    """Choose every new bit once. Preserve the four-name block and blank O."""
    free = [(i,j) for i,j in combinations_with_replacement(range(n),2)
            if O not in (i,j) and j >= 4]
    for bits in product((0,1),repeat=len(free)):
        q = list(map(set,BASE)) + [set() for _ in range(n-4)]
        for (i,j),bit in zip(free,bits):
            if bit:
                q[i].add(j)
                q[j].add(i)
        yield tuple(map(frozenset,q))


def key(q, fixed=4):
    return min(code(q,tuple(range(fixed))+p) for p in permutations(range(fixed,len(q))))


def main():
    # If only E is old, the rule asks for just (E,E,E) in the first return.
    for n in (2,3,4):
        direct = set()
        for q in tables(n):
            d = directions(q)
            if first_return(q,links(q,d))[E,E,E] and second_return(q,d):
                direct.add(key(q,1))
        print('From E alone, size',n,'gives',len(direct),'patterns')
        assert len(direct)==(6 if n==4 else 0)

    five = add(BASE,{J})
    six = add(five,{P})
    for q in (BASE,five,six):
        d,l,bad = test(q)
        assert second_return(q,d)
        print(code(q,range(len(q))), 'old tests passed',8-len(FIRST & bad),
              'of 8 and',64-len(bad),'of 64')
        if q==five:
            assert FIRST & bad == {(E,O,E),(O,O,E)}
            assert (O,O) in l[O,P] and (O,E) in l[O,P]
            assert T not in d[F] and (q[O]&d[F])==(q[P]&d[F])
            assert len(bad)==22
        else:
            assert (O,E) not in l[O,O]
            assert bad == {(E,F,F),(E,F,J),(O,J,E),(O,J,F),(F,E,E),(F,E,J)}
            assert (F,J) in l[O,E] and (E,O) in l[O,E]
        if q==six:
            assert T in d[F] and (q[O]&d[F])!=(q[P]&d[F])

    # Hold the eight older answers fixed and test the second return everywhere.
    for n in (5,6):
        shapes = {}
        for q in extensions(n):
            k = key(q)
            if k in shapes:
                continue
            d,l,bad = test(q)
            shapes[k]=(len(set(q))==n,not (FIRST & bad),not bad)
            if (n==5 or len(set(q))==n) and not (FIRST & bad):
                shapes[k]+= (second_return(q,d),)
        distinct = [k for k,v in shapes.items() if v[0] and v[1]]
        passed = [k for k in distinct if shapes[k][-1]]
        print(n,'names,',len(shapes),'shapes,',len(distinct),'distinct-row shapes keep the eight,',
              len(passed),'of these also pass the entire second return')
        assert not any(v[2] for v in shapes.values())
        if n==5:
            assert not passed
            assert sum(v[1] and v[-1] for v in shapes.values())==4
        else:
            assert passed == [key(six)]


if __name__=='__main__':
    main()
