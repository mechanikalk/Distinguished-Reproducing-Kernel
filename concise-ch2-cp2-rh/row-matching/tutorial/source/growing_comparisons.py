"""Explore the illustrative inclusion rule and a separate two-step motion test.

A table here records comparisons already extracted from a state. States may
change. Extensions keep previously established comparisons and add a row type.
No symmetry is a filter. The two experiments use different rules.
"""
from itertools import product,permutations


def compare(q):
    """Does the first row answer yes wherever the second does?"""
    return tuple(''.join(str(int(all(x >= y for x,y in zip(a,b)))) for b in q)
                 for a in q)


def extensions(r):
    n=len(r)
    for s in product('01',repeat=2*n+1):
        yield tuple(a+b for a,b in zip(r,s)) + (''.join(s[n:]),)


def survives(q):
    return len(set(q))==len(q) and compare(q)==q


def symmetries(q):
    """Nonidentity simultaneous row and column permutations."""
    n=len(q)
    return [p for p in permutations(range(n)) if p!=tuple(range(n))
            and all(q[i][j]==q[p[i]][p[j]] for i in range(n) for j in range(n))]


def continuations(r):
    return [q for q in extensions(r) if survives(q)]


def check():
    seed=('11','01')
    three=('111','011','001')
    four=('1111','0110','0010','0011')
    other=('1111','0110','0010','0001')
    assert survives(seed) and three in continuations(seed)
    assert four in continuations(three) and other in continuations(three)
    assert symmetries(four)==[(0,3,2,1)] and not symmetries(other)
    for size in (2,3,4):
        # All raw data tables. The induced comparison is always stable.
        for cells in product('01',repeat=size**2):
            q=tuple(''.join(cells[i:i+size]) for i in range(0,len(cells),size))
            k=compare(q)
            assert compare(k)==k
    stages=[seed]
    for n in (3,4,5):
        candidates=len(stages)*2**(2*n-1)
        stages=[s for r in stages for s in continuations(r)]
        print(n,'names:',candidates,'proposals,',len(stages),'distinct-row tables,',
              sum(bool(symmetries(s)) for s in stages),'admit a nonidentity relabeling')
        if n==4:
            assert len(stages)==66
            assert sum(bool(symmetries(s)) for s in stages)==26
    print('The ten extensions of the chosen chain')
    for s in continuations(three):
        t=continuations(s)
        print('/'.join(s),symmetries(s),len(t),'ways to add a fifth name')
    assert len(continuations(four))==18
    assert sum((0,3,2,1,4) in symmetries(q) for q in continuations(four))==10
    assert len(continuations(other))==19
    assert len(continuations(three))==10
    assert sum(bool(symmetries(s)) for s in continuations(three))==3
    for n in (2,3,4):
        # A,B are the exchanged row types. Try every function, including
        # irreversible ones. No assumption of a permutation or a cycle.
        moves=[h for h in product(range(n),repeat=n) if h[h[0]]==1 and h[h[1]]==0]
        print(n,'names,',n**n,'one-step maps,',len(moves),'square to an exchange on A,B',moves)
        assert len(moves)==(2 if n==4 else 0)


if __name__=='__main__':
    check()
