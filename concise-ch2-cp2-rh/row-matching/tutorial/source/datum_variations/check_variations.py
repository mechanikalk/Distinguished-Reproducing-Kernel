"""Finite audits for What must survive? Standard Python 3.10+, no imports from Lean.
Usage: python3 -B check_variations.py > results.json
The calculations test the finite claims in the report. They never define the Lean datum.
"""
from collections import Counter
from itertools import product, permutations
from math import comb, prod
import json

# Clockwise. Positions are the two off-diagonal bits, A to D and D to A.
states = ((0,0),(1,0),(1,1),(0,1))
ids = range(4)
rev = (0,3,2,1)
maps = list(product(ids, repeat=4))

def canon(t):
    seen = {}
    return tuple(seen.setdefault(x,len(seen)) for x in t)

partitions = sorted({canon(t) for t in maps})

def same(k,t):
    return all(k[i] == k[t[i]] for i in ids)

def square():
    counts, masks, shifts, by_size = Counter(), set(), Counter(), Counter()
    for k in partitions:
        mask=tuple(k[i]!=k[(i+1)%4] for i in ids)
        counts[sum(mask)]+=1
        masks.add(mask)
        by_size[tuple(sorted(Counter(k).values(),reverse=True))]+=1
        h=tuple(d for d in ids if all(k[states.index((a^states[d][0], b^states[d][1]))]==k[i]
                                      for i,(a,b) in enumerate(states)))
        shifts[h]+=1
        # Any partition can be realized by sending each input to its first class member.
        f=tuple(k.index(k[i]) for i in ids)
        assert canon(f)==k and same(f,f)
        for t in maps:
            if not same(k,t): continue
            # A distinct operator per class, acting on all four possible inputs.
            operators={b:tuple(t[i] if k[i]==b else k.index(b) for i in ids) for b in set(k)}
            assert len(set(operators.values()))==len(set(k))
            assert all(operators[k[i]][i]==t[i] and operators[k[i]]==operators[k[t[i]]] for i in ids)
    assert len(partitions)==15 and len(masks)==12
    assert [counts[j] for j in range(5)] == [1,0,6,4,4]
    ret=[t for t in maps if same(t,t)]
    assert len(ret)==sum(comb(4,r)*r**(4-r) for r in range(1,5))==41
    assert {canon(t) for t in ret}==set(partitions)
    nontrivial=[k for k in partitions if len(set(k))>=2]
    moving=[k for k in nontrivial if min(Counter(k).values())>=2]
    assert len(moving)==3
    movemaps=[(k,t) for k in nontrivial for t in maps if same(k,t)
              and all(t[i]!=i and t[rev[i]]==rev[t[i]] for i in ids)]
    assert movemaps==[((0,1,0,1),(2,3,0,1))]
    # Arbitrary directed relations, including optional loops. Keep a genuine
    # out-neighbor at each state and check simultaneous transpose of endpoints.
    checked, legal, survivor = 0,0,set()
    for rows in product(range(16),repeat=4):
        checked+=1
        if not all(rows[i] & ~(1<<i) for i in ids): continue
        if not all(bool(rows[i]>>j&1)==bool(rows[rev[i]]>>rev[j]&1) for i in ids for j in ids): continue
        legal+=1
        for k in nontrivial:
            if all(k[i]==k[j] for i in ids for j in ids if rows[i]>>j&1):
                survivor.add((k,rows))
    assert checked==65536 and len(survivor)==8
    assert {k for k,r in survivor}=={(0,1,0,1)}
    assert all({j for j in ids if j!=i and rows[i]>>j&1}=={(i+2)%4}
               for k,rows in survivor for i in ids)
    both=(2,3,0,1)
    active=(both,rev,both,rev)
    assert all(active[i][i]==both[i] and active[both[i]]==active[i] for i in ids)
    local={}
    for c,d in product((0,1),repeat=2):
        f={(0,0):0,(1,1):1,(1,0):c,(0,1):d}
        t=tuple(states.index((f[a,b],f[b,a])) for a,b in states)
        local[str(c)+str(d)] = {'map':t, 'idempotent':same(t,t)}
    assert sum(x['idempotent'] for x in local.values())==3
    return {'states_clockwise':states, 'partitions':len(partitions),
        'size_pattern':{str(k):v for k,v in by_size.items()},
        'edges_changed':[counts[i] for i in range(5)],
        'different_edge_patterns':[sum(sum(m)==n for m in masks) for n in range(5)],
        'sets_of_universal_flips':{str(k):v for k,v in shifts.items()},
        'partitions_stable_under_transpose':sum(canon(tuple(k[i] for i in rev))==k for k in partitions),
        'partitions_identifying_transposes':sum(same(k,rev) for k in partitions),
        'idempotents_by_image_size':dict(Counter(len(set(t)) for t in ret)),
        'joint_change':{'all_maps':len(maps),'deterministic_solutions':movemaps,
                        'all_relations':checked,'moving_transpose_closed':legal,
                        'nonconstant_solutions_including_optional_loops':len(survivor)},
        'local_pair_tests':local}

def reverse(q,n):
    return tuple(q[j*n+i] for i in range(n) for j in range(n))

def rename(q,p):
    return tuple(q[i*len(p)+j] for i in p for j in p)

def unit(q,n):
    e=[i for i in range(n) if q[n*i+i]]
    return e[0] if len(e)==1 else None

def bigger(n):
    # k says whether the unit contacts any other point in either direction.
    # Every other unordered pair is changed to equal bits. On unequal inputs,
    # the chosen k breaks the tie. On equal inputs both answers are reversed.
    def rule(q):
        e=unit(q,n)
        b=int(any(q[n*i+e] or q[n*e+i] for i in range(n) if i!=e))
        return e,b
    def apply(q,b):
        e=unit(q,n)
        def cell(i,j):
            a,c=q[i*n+j],q[j*n+i]
            if i==j or e in (i,j):return a
            return 1-a if a==c else b
        return tuple(cell(i,j) for i in range(n) for j in range(n))
    def step(q):return apply(q,rule(q)[1])
    results=Counter()
    for q in product((0,1),repeat=n*n):
        if unit(q,n) is None: continue
        r=step(q)
        assert q!=r and rule(q)==rule(r)
        assert step(reverse(q,n))==reverse(r,n)
        assert all(step(rename(q,p))==rename(r,p) for p in permutations(range(n)))
        results[sum(i!=j for i,j in zip(q,r))]+=1
    if n==3: assert results=={1:96,2:96}
    return results

def orbit_test(n):
    # Unit is an external common scale. Domain consists of all Boolean relations.
    # For n=2 exhaust all invariant image sets and independent choices by orbit.
    # For n=3 count eligible ordered pairs using the proved orbit criterion.
    ps=list(permutations(range(n)))
    tables=list(product((0,1),repeat=n*n))
    orbit={q:{rename(q,p) for p in ps} for q in tables}
    stab={q:{p for p in ps if rename(q,p)==q} for q in tables}
    reps=sorted({min(orbit[q]) for q in tables})
    eligible={(q,r) for q in tables for r in tables if q==r or (r not in orbit[q] and stab[q]<=stab[r])}
    answer={'tables':len(tables),'unlabelled':len(reps),'pairs_including_identity':len(eligible)}
    if n==2:
        seen=set()
        number=0
        # Pick the orbits fixed pointwise, then count choices of images for all the rest.
        for flags in product((False, True),repeat=len(reps)):
            fixed={q for i,s in enumerate(reps) if flags[i] for q in orbit[s]}
            choices=[[s] if s in fixed else [r for r in fixed if stab[s]<=stab[r]] for s in reps]
            # The choices of different domain orbits are independent. Count
            # the Cartesian product without materializing nearly 2M maps.
            multiplicity=prod(map(len,choices))
            if not multiplicity: continue
            number+=multiplicity
            for s,targets in zip(reps,choices):
                for r in targets:
                    assert r in fixed and stab[s]<=stab[r]
                    seen.update((rename(s,p),rename(r,p)) for p in ps)
        assert number==sum(comb(4,x)*comb(6,y)*x**(4-x)*(x+2*y)**(6-y)
                           for x in range(5) for y in range(7))==1973021
        assert seen==eligible
        answer['equivariant_idempotents']=number
    return answer

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    print(json.dumps({'square':square(),'three_names':bigger(3),'orbit_counts':[orbit_test(n) for n in (2,3)]},indent=2))
