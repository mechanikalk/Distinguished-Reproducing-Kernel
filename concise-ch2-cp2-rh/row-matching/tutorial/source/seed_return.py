"""Finite experiments for the tutorial. Run with python3 -B source/seed_return.py.

Every test uses only the names on the page. E is the observed diagonal yes.
O is a designated blank. No coordinates, rank filter or ambient model.
A local test is not the full Lean datum.
"""
from itertools import combinations_with_replacement, permutations, product

E, O = 0, 1


def tables(n):
    """All symmetric tables with EE yes and O blank, including repeated rows."""
    free = [(a,b) for a,b in combinations_with_replacement(range(n),2)
            if O not in (a,b) and (a,b) != (E,E)]
    for bits in product((0,1), repeat=len(free)):
        q = [set() for _ in range(n)]
        q[E].add(E)
        for (a,b),hit in zip(free,bits):
            if hit:
                q[a].add(b)
                q[b].add(a)
        yield tuple(map(frozenset,q))


def code(q, order):
    return '/'.join(''.join('1' if j in q[i] else '0' for j in order) for i in order)


def canonical(q):
    """Keep all existing names fixed, rename only new names."""
    return min(code(q,(E,O)+p) for p in permutations(range(2,len(q))))


def directions(q):
    # Directions.lean, Contact.A
    return [{j for j,s in enumerate(q) if r == s or r.isdisjoint(s)} for r in q]


def links(q, axes):
    """RHViews.lean, ActiveLink. Invariants are constant on components.
    Conversely membership in any one component is itself an invariant.
    """
    X = range(len(q))
    readings = [[row & axis for row in q] for axis in axes]
    edges = {p:set() for p in product(X,repeat=2)}
    for e,f,k in product(X,repeat=3):
        if e not in q[e] or not q[f] or readings[e][f] or not readings[e][k]:
            continue
        choices = [[a for a in axes[e] if readings[k][a] == readings[k][r]]
                   for r in X]
        for r,s in edges:
            if readings[f][r] != readings[f][s]:
                continue
            for a,b in product(choices[r],choices[s]):
                edges[r,s].add((a,b))
                edges[a,b].add((r,s))
    component = {}
    for start in edges:
        if start in component:
            continue
        seen = {start}
        queue = [start]
        while queue:
            p = queue.pop()
            for v in edges[p] - seen:
                seen.add(v)
                queue.append(v)
        for p in seen:
            component[p] = seen
    return component


def first_return(q, link):
    """Right side of the first equivalence, indexed by (start,row,column)."""
    def returns(x,k,t):
        return any(not q[o] and (x,z) in link[d,o]
                   for d,o in link[x,k] for z in q[t])
    return {triple:returns(*triple) for triple in product(range(len(q)),repeat=3)}


def second_return(q, axes):
    """Test the second equivalence on the entire finite candidate."""
    X = range(len(q))
    def views(s):
        return [{s[i] for i in d} for d in axes]
    def transpose(s):
        return tuple(frozenset(i for i in X if j in s[i]) for j in X)
    # Each row is visible in its own direction. Any same-view table must
    # therefore use only rows of q. q is symmetric by construction.
    target = views(q)
    allowed = [s for s in product(set(q),repeat=len(q))
               if views(s)==target and views(transpose(s))==target]
    assert q in allowed
    blank = tuple(frozenset() for _ in X)
    def through(r,s,x):
        return frozenset().union(*(s[i] for i in X if r[x]==q[i]))
    def works(e,x,t):
        for s in allowed:
            inner = [through(s,t,i) for i in X]
            if (through(t,inner,e) & axes[e]) != (s[x] & axes[e]):
                return False
        return True
    return all(any(works(e,x,t) for t in allowed+[blank])
               for e in X if e in q[e] for x in axes[e])


def audit():
    def run(q):
        d = directions(q)
        r = first_return(q,links(q,d))
        def exact(domain):
            return all(r[x,k,t] == (t in q[k]) for x,k,t in product(domain,repeat=3))
        second = second_return(q,d)
        return (r[E,E,E], exact((E,O)), exact((E,O)) and second,
                exact(range(len(q))) and second)
    one = (frozenset({E}),)
    assert not first_return(one,links(one,directions(one)))[E,E,E]
    assert second_return(one,directions(one))
    print('n | labelled | up to renaming | seed | old triples | old + second | full')
    for n in (2,3,4):
        labelled = list(tables(n))
        shapes = {}
        for q in labelled:
            key = canonical(q)
            flags = run(q)
            assert shapes.setdefault(key,flags) == flags
        counts = tuple(sum(col) for col in zip(*shapes.values()))
        print(n,len(labelled),len(shapes),*counts,sep=' | ')
        assert counts == ((6,1,1,0) if n==4 else (0,0,0,0))
    survivors = [key for key,flags in shapes.items() if flags[2]]
    assert survivors == ['1001/0000/0011/1010']
    print('Unique old-triple survivor',survivors[0])
    for b in [0,1]:
        q = tuple(map(frozenset,({0,3},set(),{3}|({2} if b else set()),{0,2})))
        link = links(q,directions(q))
        r = first_return(q,link)
        assert r[E,E,E] and second_return(q,directions(q))
        if b==0:
            assert (E,E) in link[E,O] and r[E,O,E]
            print('F,F = 0 gives a false yes at (O,E) starting at E.')
        else:
            assert link[2,E] == {(2,E)} and not r[2,E,E]
            print('F,F = 1 loses the yes at (E,E) starting at F.')


if __name__ == '__main__':
    audit()
