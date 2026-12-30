"""Standalone, standard-library reproducibility checks. Use --sources at the project location."""
from itertools import combinations, combinations_with_replacement, product, permutations
from pathlib import Path
from math import comb, factorial, gcd
from hashlib import sha256
import json, sys, re
from seed_return import directions, links, first_return, second_return

base = Path(__file__).resolve().parent
src = (base/'Renewal.lean').read_text()
def hashfile(path): return sha256(path.read_bytes()).hexdigest()
def source_check():
    fpl = base.parents[2]
    rh = fpl/'concise-ch2-cp2-rh'
    paths = {'Row': rh/'Directions.lean', 'A':rh/'Directions.lean', 'Agree':rh/'Directions.lean',
             'Origin':fpl/'concise-ch2-cp2/verification/work-intrinsic-return-row-search/signed/standalone/Exact.lean',
             'ReadThrough':rh/'profiles/RHViews.lean',
             'VisibleRows':rh/'profiles/RHViews.lean','SameViews':rh/'profiles/RHViews.lean',
             'ActiveLink':rh/'profiles/RHViews.lean','Projection':rh/'polarization/RHPolarSelection.lean'}
    def norm(s):return ''.join(s.split())
    def decl(s,name):return s.split('\ndef '+name+' ',1)[1].split('\n\n',1)[0]
    for name,path in paths.items():
        original=path.read_text()
        if name=='Projection':
            body = norm(decl(src,name).split(':=',1)[1])
            given = norm(original.split('theorem polar_select (given : ',1)[1])
            assert given.startswith('(∃xy,Qxy)∧('+body+')∧'), name
        else: assert norm(decl(src,name))==norm(decl(original,name)), name
    assert hashfile(base/'seed_return.py')==hashfile(rh/'row-matching/tutorial/source/seed_return.py')
    files=set(paths.values()) | {rh/'RHNineBase.lean',rh/'RHNineTable.lean',rh/'RHNineRead.lean',
        rh/'profiles/RHViewsProduct.lean',rh/'profiles/RHReadingFamily.lean',rh/'row-matching/tutorial/source/seed_return.py',
        fpl/'v2/papers/logicality/revisions/2026-10-26-no-growth/main.tex',
        fpl/'v2/Drk/Papers/Logicality/Core.lean',fpl/'v2/Drk/Papers/Logicality/DRKBridge.lean',
        fpl/'v2/Drk/Papers/Logicality/TraceSelfRepresentation.lean',
        fpl/'v2/Drk/Papers/Logicality/History.lean',
        fpl/'v2/Drk/Papers/Logicality/WitnessEvaluation.lean',
        fpl/'v2/Drk/Papers/Logicality/AdmissionReflection.lean',
        fpl/'v2/Drk/Papers/Logicality/NativeEquations.lean',
        fpl/'v2/Drk/Papers/Logicality/NativeExecution.lean',
        fpl/'v2/Drk/Papers/Logicality/NativeQuantifiers.lean',
        fpl/'v2/Drk/Papers/Logicality/ReproductiveSatisfaction.lean',
        fpl/'v2/Drk/Papers/Logicality/KernelOrbit.lean',
        fpl/'v2/Drk/Papers/Logicality/FormulaWitness.lean',
        fpl/'v2/Drk/Papers/Logicality/ArithmeticCoding.lean',
        fpl/'v2/Drk/Papers/Logicality/FormulaCoding.lean',
        fpl/'v2/Drk/Papers/Logicality/Presentation.lean',
        fpl/'v2/Drk/Papers/Logicality/Symmetry.lean',
        fpl/'v2/Drk/Papers/NoFreeParameters/CarriedAnchorFrame.lean',
        fpl/'v2/Drk/Papers/NoFreeParameters/SuccessiveReturnEvaluation.lean',
        fpl/'v2/Drk/Papers/NoFreeParameters/ActualSuccessorCovariance.lean',
        fpl/'v2/.lake/packages/mathlib/Mathlib/Data/Nat/Pairing.lean',
        fpl/'v2/papers/logicality/internal-authority.md',
        fpl/'v2/Drk/Papers/NoFreeParameters/GlobalReturnSuccessor.lean',
        fpl/'v2/Drk/Papers/NoFreeParameters/IntrinsicPhaseSuccessor.lean',
        fpl/'v2/Drk/Papers/NoFreeParameters/PhaseSectionCalculation.lean',
        fpl/'v2/papers/logicality/lean.md',rh/'ExactReturn.lean',rh/'observability/README.md',rh/'thermodynamics/THERMODYNAMIC-LAWS.md',
        fpl/'v2/papers/compact-dual-and-riemann/compact-dual-selection.tex'}
    return {str(p.relative_to(fpl)):hashfile(p) for p in sorted(files)}
def test_maps(n):
    X=range(n)
    count=full=stable=roles=fours=0
    for f in product(X,repeat=n):
        count+=1
        for mask in range(1,1<<n):
            D={x for x in X if mask>>x&1}
            if {f[x] for x in D}!=D:continue
            full+=1
            assert len(set(f[x] for x in D))==len(D)
            for x in D:
                y=f[x]
                for _ in range(len(D)-1):
                    if y==x:break
                    y=f[y]
                assert y==x
            if all(f[f[x]]==f[x] for x in D):
                stable+=1;assert all(f[x]==x for x in D)
        if len(set(f))<n:continue
        # All surjective maps on X, not just a canonical representative.
        for d in product(X,repeat=n):
            ok=all((f[x]==t)==(f[t]==d[x]) for x,t in product(X,repeat=2))
            assert ok == all(d[x]==f[f[x]] for x in X)
            if not ok:continue
            roles+=1
            if all(d[d[x]]==x for x in X) and any(d[x]!=x for x in X):
                fours+=1
                for x in X:
                    if d[x]!=x:assert len({x,f[x],d[x],f[d[x]]})==4
    assert full==sum(comb(n,k)*factorial(k)*n**(n-k) for k in range(1,n+1))
    assert stable==(n+1)**n-n**n and roles==factorial(n)
    return dict(n=n,maps=count,nonempty_domains_paired_with_map=full,idempotent_cases=stable,role_pairs=roles,moving_double_roles=fours)

def scan(n):
    # Unlabelled symmetric, distinct-row tables. Last name is the unique blank.
    m=n-1; X=range(m)
    pairs=list(combinations_with_replacement(X,2)); seen=set()
    reduced=overlap=partial=silent=projection=0
    first=[]
    for b in range(1<<len(pairs)):
        if b in seen:continue
        rows=[set() for _ in range(n)]
        for i,(x,t) in enumerate(pairs):
            if b>>i&1:rows[x].add(t);rows[t].add(x)
        q=tuple(map(frozenset,rows))
        if len(set(q))!=n:continue
        seen.update(sum(1<<i for i,(x,t) in enumerate(pairs) if p[t] in q[p[x]]) for p in permutations(X))
        reduced+=1
        if not any(q[x]&q[y] for x,y in product(X,repeat=2) if x!=y):continue
        overlap+=1
        if set.intersection(*[set(q[x]) for x in X]):continue
        partial+=1
        axes=directions(q)
        if not any(e in q[e] and q[f].isdisjoint(axes[e]) for e,f in product(X,repeat=2)):continue
        silent+=1
        ret=first_return(q,links(q,axes))
        if all(ok==(t in q[k]) for (x,k,t),ok in ret.items()):
            projection+=1;first.append(b)
    return dict(n=n,bitstrings=1<<len(pairs),reduced=reduced,overlap=overlap,
                no_common=partial,silent=silent,first_return=projection,first_codes=first)
def order():
    q=tuple(map(frozenset,({0},{1},{2},set())))
    axes=directions(q)
    assert all(len(a)==4 for a in axes)
    X=range(4)
    def views(T): return all({T[i] for i in a}==set(q) and {frozenset(k for k in X if i in T[k]) for i in a}==set(q) for a in axes)
    # Exhaust the view class, including the zero possibility separately.
    V={T for T in product(q,repeat=4) if views(T)}
    perms=list(permutations(range(3)))
    assert V=={tuple(q[i] for i in p+(3,)) for p in perms}
    def works(e,x,s,t):return t[s[t[e]]]==s[x]
    result=[[k for k,t in enumerate(perms) if works(0,1,s,t)] for s in perms]
    assert not set.intersection(*map(set,result)) and all(result)
    assert all(any(works(e,x,s,t) for t in perms) for e,x,s in product(range(3),range(3),perms))
    # At x=3 (the blank), a zero witness works for all s. For x live it cannot.
    assert not second_return(q,axes)
    return dict(permutations=perms,local_solutions_by_index=result,universal=[])
def common_change():
    # Two different productive systems, with and without an extra step from A to O.
    X = range(5)
    base = tuple(frozenset({(x+1)%4,(x+2)%4}) for x in range(4))+(frozenset({4}),)
    extra = (base[0]|{4},)+base[1:]
    def observe(R):
        assert all(R) and set.union(set(), *R)==set(X)
        return tuple(frozenset(y for y in X if (R[x]-{x}) & (R[y]-{y})) for x in X)
    q = observe(base)
    assert q==observe(extra) and base!=extra
    code = lambda R:[''.join('1' if j in r else '0' for j in X) for r in R]
    assert code(q)==['11010','11100','01110','10110','00000']
    a=directions(q)
    assert a==[{x,4} for x in range(4)]+[set(X)]
    # Directly verify the two elementary projections with e=k=A, f=C.
    e,k,f=0,0,2
    assert e in q[e] and q[f] and not q[f]&a[e] and q[k]&a[e]
    for r,t in [(1,1),(1,3)]:
        assert q[r]&a[f]==q[t]&a[f] and e in a[e]
        assert q[r]&a[k]==q[e]&a[k]==q[t]&a[k]
    l=links(q,a)
    ret=first_return(q,l)
    assert len(l[0,0])==25 and all(b==(t!=4) for (x,i,t),b in ret.items())
    assert ret[1,3,1] and 1 not in q[3] and second_return(q,a)
    return dict(actions=[code(base),code(extra)],common_change=code(q),second_return=True,
                first_return=False,wrong_cell_with_start=['B','D','B'],linked_pairs=len(l[0,0]))
def continuations(n):
    """All labelled possible-step relations on n admitted states, no fixed update."""
    X=range(n); states=frozenset(X)
    stable=0; fewest=None
    full=contrast=conflict=common=deterministic=pairwise_only=forced_change=0
    def selfmatch(R, code):
        views=[{code[j] for j in r} for r in R]
        return all((code[a]==code[b])==(views[a]==views[b]) for a,b in product(X,repeat=2))
    candidates=[frozenset(i for i in X if mask>>i&1) for mask in range(1,1<<n)]
    for R in product(candidates,repeat=n):
        if frozenset.union(*R)!=states: continue
        full+=1
        # An invariant yes/no answer is constant on the undirected component
        # containing the first state. Compare a search over bits with connectivity.
        seen={0}
        while True:
            larger=seen|{j for i in seen for j in R[i]|{k for k in X if i in R[k]}}
            if larger==seen:break
            seen=larger
        split=any(all((mask>>i&1)==(mask>>j&1) for i in X for j in R[i])
                  for mask in range(1,1<<(n-1)))
        assert split==(len(seen)<n)
        if split:
            stable+=1
            missing=n*n-sum(map(len,R))
            fewest=missing if fewest is None else min(fewest,missing)
        diff=len(set(R))>1
        separate=any(R[i].isdisjoint(R[j]) for i in X for j in range(i))
        same=bool(frozenset.intersection(*R))
        single=all(len(r)==1 for r in R)
        changing=all(i not in R[i] for i in X)
        assert diff==any(len(r)<n for r in R)
        assert not separate or (diff and not same)
        assert not single or separate==(n>1)
        assert not changing or not same
        # Losing all state names remains a fixed point in both time directions.
        back=tuple(frozenset(i for i in X if j in R[i]) for j in X)
        assert selfmatch(R,[0]*n) and selfmatch(back,[0]*n)
        if single:assert selfmatch(R,list(X))
        contrast+=diff;conflict+=separate;common+=same;deterministic+=single
        pairwise_only+=not separate and not same
        forced_change+=changing
    assert full==sum((-1)**i*comb(n,i)*(2**(n-i)-1)**n for i in range(n+1))
    assert contrast==full-1 and deterministic==factorial(n)
    assert common+conflict+pairwise_only==full
    assert fewest==(None if n==1 else 2*(n-1))
    return dict(n=n,renewing=full,split_invariant=stable,minimum_missing_for_invariant=fewest,
                different_menus=contrast,disjoint_pair=conflict,
                common_move=common,pairwise_but_no_global=pairwise_only,
                single_valued=deterministic,always_change=forced_change)

def partial_patterns(n):
    # Bits in yes/no constrain distinct cells. All remaining cells are open.
    # Directly enumerate complete tables first, then check every partial pattern.
    N=n*n; full=(1<<N)-1
    rows=[sum(1<<(i*n+j) for j in range(n)) for i in range(n)]
    cols=[sum(1<<(i*n+j) for i in range(n)) for j in range(n)]
    masks=rows+cols
    valid=[v for v in range(full+1) if all(v&m for m in masks)]
    total=allowed=positive_only=0
    for ban in range(full+1):
        free=full ^ ban
        yes=free
        while True:
            total+=1
            ok=any(not v&ban and v&yes==yes for v in valid)
            assert ok==all(m&free!=0 for m in masks)
            if ok:
                assert free in valid
                allowed+=1
            if ban==0:
                positive_only+=1
                assert ok and full in valid
            if yes==0:break
            yes=(yes-1)&free
    assert total==3**N and positive_only==2**N
    return dict(n=n,partial=total,can_complete=allowed,cannot_complete=total-allowed,
                positive_only=positive_only)

def proposal_records(n):
    """All complete labelled candidate graphs. Refine jointly by the sets of
    reachable classes. No live/dead labels or initial differences are supplied."""
    X=range(n)
    destinations=[tuple(i for i in X if mask>>i&1) for mask in range(1<<n)]
    total=closed=mixed=closed_mixed=refined=0
    sizes=[0]*n
    for R in product(destinations,repeat=n):
        total+=1
        ok=all(R[t] for row in R for t in row)
        live=tuple(bool(row) for row in R)
        different=len(set(live))>1
        closed+=ok
        mixed+=different
        closed_mixed+=ok and different
        code=(0,)*n
        while True:
            views=tuple(frozenset(code[t] for t in row) for row in R)
            ids={}
            new=tuple(ids.setdefault(v,len(ids)) for v in views)
            if new==code:break
            assert len(ids)>len(set(code))
            code=new
        k=len(ids)
        sizes[k-1]+=1
        assert (k>1)==different
        # Check both directions, including the fixed point on all failed graphs.
        assert all((code[a]==code[b])==(views[a]==views[b]) and
                   (code[a]!=code[b] or live[a]==live[b]) for a,b in product(X,repeat=2))
        if ok:assert k==len(set(live))
        refined+=k>2
    assert total==2**(n*n)==sum(sizes)
    assert mixed==total-1-(2**n-1)**n
    assert closed==1+sum(comb(n,k)*(2**k-1)**k for k in range(1,n+1))
    assert closed_mixed==closed-1-(2**n-1)**n
    return dict(n=n,graphs=total,closed=closed,mixed=mixed,closed_mixed=closed_mixed,
                more_than_two=refined,by_final_classes=sizes)

def reuse_cases(n):
    """Subsets of the n by n board of complete proposals. A cell is an
    applicable pair, not a transition and not a contact of the geometry."""
    rows=[sum(1<<(i*n+j) for j in range(n)) for i in range(n)]
    cols=[sum(1<<(i*n+j) for i in range(n)) for j in range(n)]
    # Cross all components once, then compute the finite closure by iterating.
    all_sets=(1<<(n*n))-1
    safe=corner=connected=both=0
    cells=[(i,j,1<<(i*n+j)) for i in range(n) for j in range(n)]
    for initial in range(1,all_sets+1):
        hull=sum(bit for i,j,bit in cells if rows[i]&initial and cols[j]&initial)
        found=initial
        while True:
            present=[(i,j) for i,j,bit in cells if bit&found]
            new=found
            for i,_ in present:
                for _,j in present:
                    new|=1<<(i*n+j)
            if new==found:break
            found=new
        assert hull==found
        safe+=hull==initial
        # Sharing a row or column links the cells. Follow these links
        # without first checking whether the board fills its rectangle.
        reached=initial&(-initial)
        while True:
            new=reached
            for line in rows+cols:
                if line&reached:new|=line&initial
            if new==reached:break
            reached=new
        linked=reached==initial
        # Rows that overlap must have identical neighbourhoods exactly
        # when each three occupied corners give the fourth.
        masks=[(initial>>(i*n))&((1<<n)-1) for i in range(n)]
        local=all(u==v or not u&v for u in masks for v in masks)
        connected+=linked
        corner+=local
        both+=linked and local
        assert (linked and local)==(hull==initial)
    assert safe==(2**n-1)**2
    return dict(n=n,nonempty=all_sets,all_crosses_pass=safe,failed_cross=all_sets-safe,
                connected=connected,local=corner,both=both)

def timing(m,n):
    """Compare simultaneous and separate moves. Check every starting pair."""
    points=set(product(range(m),range(n)))
    cycles=set()
    for start in sorted(points):
        i,j=start
        orbit=set()
        while (i,j) not in orbit:
            orbit.add((i,j))
            i,j=(i+1)%m,(j+1)%n
        assert (i,j)==start and len(orbit)*gcd(m,n)==m*n
        assert orbit=={(a,b) for a,b in points if (a-b-i+j)%gcd(m,n)==0}
        cycles.add(frozenset(orbit))
        reached={start}
        while True:
            new=reached|{((a+1)%m,b) for a,b in reached}|{(a,(b+1)%n) for a,b in reached}
            if new==reached:break
            reached=new
        assert reached==points
    assert len(cycles)==gcd(m,n)
    return dict(m=m,n=n,together=len(orbit),separate=len(reached),cycles=len(cycles))

def domain_checks():
    """Independent 2 by 2 factors. Compute viable cases by searching all
    possible joint domains, including those that do not split as a product."""
    def domains(points,edges,eligible):
        choices=[{a for k,a in enumerate(points) if mask>>k&1} for mask in range(1<<len(points))]
        def good(W):
            pairs={(a,b) for a,b in edges if a in W}
            return W<=eligible and W=={a for a,b in pairs}=={b for a,b in pairs}
        return [W for W in choices if good(W)]
    X=[0,1]
    pairs=list(product(X,repeat=2))
    factors=[]
    for mask in range(16):
        R={p for i,p in enumerate(pairs) if mask>>i&1}
        for c in range(4):
            C={x for x in X if c>>x&1}
            factors.append((R,C,set().union(*domains(X,R,C))))
    count=nonempty=correlated=0
    for (R,C,U),(S,G,V) in product(factors,repeat=2):
        T={((a,b),(c,d)) for a,c in R for b,d in S}
        valid=domains(pairs,T,set(product(C,G)))
        biggest=set().union(*valid)
        assert biggest in valid and biggest==set(product(U,V))
        count+=1
        nonempty+=bool(biggest)
        correlated+=any(W!=set(product({a for a,b in W},{b for a,b in W})) for W in valid)
        for z in pairs:
            avoids=[W for W in valid if z not in W]
            assert set().union(*avoids) in avoids
    assert count==4096
    return dict(combinations=count,nonempty=nonempty,has_correlated_domain=correlated)

def restrictions(n):
    """Compare answer traces with the entire collection of broader
    conditions same universe, including the unrestricted competitor."""
    full=(1<<n)-1
    identified=total=0
    for P in range(full+1):
        broader=[q for q in range(full+1) if q!=P and q&P==P]
        for M in range(full+1):
            total+=1
            unique=all(q&M!=P&M for q in broader)
            assert unique==(P|M==full)
            if M&P==M:assert unique==(P==full)
            identified+=unique
    assert total==4**n and identified==3**n
    return dict(n=n,condition_and_named=total,identifiable=identified)

def order_checks():
    """Every pair of directed step sets on 2 x 2, one writable slot for
    each relation. Include loops, disabled operations and branching."""
    X=tuple(product(range(2),repeat=2))
    def all_relations(index):
        pairs=[(p,q) for p,q in product(X,repeat=2) if p[1-index]==q[1-index]]
        assert len(pairs)==8
        for mask in range(1<<len(pairs)):
            r={p:set() for p in X}
            for k,(p,q) in enumerate(pairs):
                if mask>>k&1:r[p].add(q)
            values={p:{q[index] for q in r[p]} for p in X}
            # An off-diagonal step in a two-element fibre can return
            # using just this type of move iff its reverse is present.
            undo=all(p in r[q] for p in X for q in r[p])
            yield r,values,undo
    A=list(all_relations(0))
    B=list(all_relations(1))
    counts={k:dict(total=0,paths=0,forks=0,stable=0) for k in ('all','full','undo','both_enabled')}
    for (r,a,rr),(s,b,ss) in product(A,B):
        rs={(i,k) for i in X for j in r[i] for k in s[j]}
        sr={(i,k) for i in X for j in s[i] for k in r[j]}
        paths=rs==sr
        forks=all(s[j]&r[k] for i in X for j in r[i] for k in s[i])
        stable=(all(a[i]==a[j] for i in X for j in s[i]) and
                all(b[i]==b[j] for i in X for j in r[i]))
        assert stable==(paths and forks)
        if rr and ss:assert stable==paths
        full=all(r[i] or s[i] for i in X) and all(any(j in r[i] or j in s[i] for i in X) for j in X)
        enabled=all(r[i] and s[i] for i in X)
        for key,test in (('all',True),('full',full),('undo',rr and ss),('both_enabled',enabled)):
            if test:
                row=counts[key]
                row['total']+=1
                row['paths']+=paths
                row['forks']+=forks
                row['stable']+=stable
    assert counts['all']['total']==65536
    assert counts['both_enabled']['total']==3**8
    assert counts['undo']['total']==2**12
    # Independently check the example with the extra mark.
    marks=set(product(range(2),repeat=3))
    def step(p):
        x,y,z=p
        return {(x,y,1-z)}|{(1-x,y,t) for t in range(2)}|{(x,1-y,t) for t in range(2)}
    def first(p):
        x,y,z=p
        return (1-x,y,z)
    def second(p):
        x,y,z=p
        return (x,1-y,x^z)
    for p in marks:
        assert len(step(p))==5 and p not in step(p)
        assert set().union(*(step(q) for q in step(p)))==marks
        for f in (first,second):
            assert f(p) in step(p) and f(f(p))==p
            assert {f(q) for q in step(p)}==step(f(p))
        x,y,z=first(second(p))
        assert second(first(p))==(x,y,1-z)
    return counts

def six_cases():
    """All boards through six occupied cells with complete readings.
    Use every row and column name. No sorting by symmetries. Each point
    must have a different partner along each of the two axes."""
    data=[]
    for m,n in product(range(2,4),repeat=2):
        points=list(product(range(m),range(n)))
        boards=all_maps=failures=perms=perm_fail=0
        for mask in range(1,1<<len(points)):
            board=tuple(p for j,p in enumerate(points) if mask>>j&1)
            if len(board)>6:continue
            if any(sum(p[0]==i for p in board)<2 for i in range(m)):continue
            if any(sum(p[1]==i for p in board)<2 for i in range(n)):continue
            boards+=1
            def choices(slot):
                return list(product(*[[j for j,q in enumerate(board)
                    if p!=q and p[1-slot]==q[1-slot]] for p in board]))
            for a,b in product(choices(0),choices(1)):
                all_maps+=1
                diff=any(a[b[i]]!=b[a[i]] for i in range(len(board)))
                failures+=diff
                if diff:assert len(board)==6
                if len(set(a))==len(set(b))==len(board):
                    perms+=1
                    perm_fail+=diff
        data.append(dict(rows=m,cols=n,boards=boards,choices=all_maps,
                         differ=failures,permutations=perms,permutation_differ=perm_fail))
    assert sum(t['boards'] for t in data)==9
    return data

def transport_cases(n):
    """Labelled relations, with both projections full. R is the event relation."""
    h=range(n)
    subsets=[tuple(i for i in h if m>>i&1) for m in range(1,1<<n)]
    total=fixed=along=unique=0
    for r in product(subsets,repeat=n):
        c=tuple(tuple(i for i in h if j in r[i]) for j in h)
        if not all(c):continue
        total+=1
        literal=all(r[i]==r[j] for i in h for j in r[i])
        equivalence=all(i in r[i] and all(i in r[j] and all(k in r[i] for k in r[j])
                                          for j in r[i]) for i in h)
        assert literal==equivalence
        endpoints=all((k in r[i])==(l in r[j])
                      for i in h for j in r[i] for k in h for l in r[k])
        readings=all(r[j]==r[k] for row in r for j in row for k in row) and all(
            c[j]==c[k] for col in c for j in col for k in col)
        assert endpoints==readings
        if endpoints:
            assert all((r[i]==r[j])==(c[i]==c[j])==bool(set(r[i])&set(r[j]))==
                       bool(set(c[i])&set(c[j])) for i in h for j in h)
        single=all(len(a)==1 for a in r+c)
        assert single==all((i==k)==(j==l)
                           for i in h for j in r[i] for k in h for l in r[k])
        fixed+=literal
        along+=endpoints
        unique+=single
    def partitions(m,k):
        if not k or not m:return int(m==k)
        return k*partitions(m-1,k)+partitions(m-1,k-1)
    assert fixed==sum(partitions(n,k) for k in range(1,n+1))
    assert along==sum(factorial(k)*partitions(n,k) for k in range(1,n+1))
    assert unique==factorial(n)
    return dict(n=n,full=total,literal=fixed,arrows=along,bijective=unique)

def check_transfers(family,read,n):
    """For each proposed replay compare raw witnesses, paired rows and the formula."""
    h=range(n)
    bits={q:read(q) for q in family}
    view={q:[{b for b in bits[q] if b==a or not a&b} for a in bits[q]] for q in family}
    profile={(q,s):frozenset(zip(bits[q],bits[s])) for q,s in product(family,repeat=2)}
    assert len(set(profile.values()))==len(family)
    def witness(q,s,r,t):
        return all(not bits[t][i] or any(view[r][i]<=view[q][j] and bits[r][i]&bits[q][j]
                and bits[t][i]&bits[s][j] for j in h) for i in h)
    def through(q,r,s):
        answer=[]
        for src in bits[r]:
            choices={bits[s][j] for j in h if bits[q][j]==src}
            assert len(choices)==1
            answer.append(next(iter(choices)))
        return tuple(answer)
    by_rows={v:k for k,v in bits.items()}
    for q,r,s in product(family,repeat=3):
        t=by_rows[through(q,r,s)]
        assert through(r,q,t)==bits[s]
        assert all(witness(q,s,r,u)==(profile[q,s]==profile[r,u])==(t==u) for u in family)
    return len(family)**4

def witness_tests(n):
    """Remove one requirement at a time on the unchanged starting table.
    Seek a spurious replay of the identity change."""
    h=range(n)
    found={}
    def views(a):return tuple({v for v in a if u==v or not u&v} for u in a)
    def columns(a):return tuple(sum(((u>>i)&1)<<j for j,u in enumerate(a)) for i in h)
    groups={}
    for q in product(range(1<<n),repeat=n):
        v=views(q)
        key=(tuple(map(frozenset,v)),tuple(map(frozenset,views(columns(q)))))
        groups.setdefault(key,[]).append(q)
    for family in groups.values():
        for q,t in permutations(family,2):
            v=views(q)
            for omit in ('input','output','views'):
                if omit in found:continue
                if all(not t[i] or any((omit=='views' or v[i]<=v[j]) and
                    (omit=='input' or q[i]&q[j]) and (omit=='output' or t[i]&q[j])
                    for j in h) for i in h):
                    found[omit]=dict(q=q,t=t)
    return found


def view_changes(n):
    """Every binary matrix Q, grouped by both indexed families of visible rows."""
    h=range(n)
    def rows(m):return tuple((m>>(i*n))&((1<<n)-1) for i in h)
    def cols(m):return tuple(sum(((m>>(i*n+j))&1)<<i for i in h) for j in h)
    def views(r):
        return tuple(frozenset(b for b in r if b==a or not a&b) for a in r)
    groups={}
    for m in range(1<<(n*n)):
        groups.setdefault((views(rows(m)),views(cols(m))),[]).append(m)
    sizes={}
    pairs=equal=uniform=checks=0
    minimum=None
    for family in groups.values():
        size=len(family)
        sizes[size]=sizes.get(size,0)+1
        checks+=check_transfers(family,rows,n)
        if size<2:continue
        edits={q:frozenset(q^s for s in family) for q in family}
        menus=len(set(edits.values()))
        if menus==1:
            uniform+=1
            assert size&(size-1)==0
        for q,r in combinations(family,2):
            pairs+=1
            equal+=edits[q]==edits[r]
            distance=(q^r).bit_count()
            assert distance>=4
            minimum=distance if minimum is None else min(minimum,distance)
            for read in rows,cols:
                a,b=read(q),read(r)
                assert set(a)==set(b)
                for i,j in zip(a,b):
                    if i!=j:assert i and j and not i&j
    perms=[sum(1<<(n*i+j) for i,j in enumerate(p)) for p in permutations(h)]
    assert groups[views(rows(perms[0])),views(cols(perms[0]))]==sorted(perms)
    menus={q:{q^s for s in perms} for q in perms}
    for q,r in permutations(perms,2):
        if n<3:assert menus[q]==menus[r]
        else:
            i=next(i for i in h if rows(q)[i]!=rows(r)[i])
            s=next(s for s in perms if rows(s)[i] not in (rows(q)[i],rows(r)[i]))
            assert q^s not in menus[r] and rows(q^s^r)[i].bit_count()==3
    omissions=witness_tests(n)
    assert set(omissions)==(set() if n==1 else {'input','output'} if n<4 else {'input','output','views'})
    assert checks==sum(size**4*count for size,count in sizes.items())
    if n==4:assert omissions['views']==dict(q=(3,5,10,12),t=(12,10,5,3))
    return dict(n=n,quadruples=checks,omissions=omissions,tables=1<<(n*n),families=len(groups),sizes=sizes,
                nontrivial=len(groups)-sizes.get(1,0),pairs=pairs,equal_masks=equal,
                uniform_nontrivial=uniform,minimum=minimum,permutation_menus=len(set(map(frozenset,menus.values()))))


def flip_rows(rows, other, both=True, directed=True):
    """Literal existential record. Cell j changes. Cell d is observed only before."""
    labels=range(len(rows))
    return frozenset((k,j,(v>>j)&1,d,(v>>d)&1)
                     for k,p in enumerate(rows) if directed or not k
                     for i,v in enumerate(rows) if not directed or p==v or not p&v
                     for j in labels if ((v^other[i])>>j)&1
                     for d in (labels if both else (j,)))

def transpose(a):
    return tuple(sum(((v>>j)&1)<<i for i,v in enumerate(a)) for j in range(len(a)))

def both_views(a):
    return tuple(tuple(frozenset(v for v in r if u==v or not u&v) for u in r)
                 for r in (a,transpose(a)))

def flip_pair(a,b,both=True,directed=True):
    return (flip_rows(a,b,both,directed),flip_rows(transpose(a),transpose(b),both,directed))

def reading_examples():
    q,r=(6,5,3),(5,6,3)
    assert transpose(q)==q and transpose(r)==r
    assert set(zip(q,r))==set(zip(r,q)) and both_views(q)!=both_views(r)
    assert flip_pair(q,r,directed=False)==flip_pair(r,q,directed=False)
    assert flip_pair(q,r)!=flip_pair(r,q)
    q,r=(1,2,4),(6,1,1)
    assert transpose(q)==q and transpose(r)==r
    assert both_views(q)!=both_views(r) and flip_pair(q,r,False)==flip_pair(r,q,False)
    assert flip_pair(q,r)!=flip_pair(r,q)
    assert (0,1,1,2,1) in flip_rows(r,q)-flip_rows(q,r)
    # Row information alone misses which names were grouped in each column.
    u,v=(1,2,1),(2,1,1)
    assert flip_rows(u,v)==flip_rows(v,u) and both_views(u)[1]!=both_views(v)[1]
    assert flip_pair(u,v)!=flip_pair(v,u)
    # A spurious second step. One of two indistinguishable copies can hide an omission.
    q,r,bad=(3,3,4),(4,4,3),(2,3,4)
    assert both_views(q)==both_views(r)!=both_views(bad)
    assert flip_pair(q,r)==flip_pair(r,q)==flip_pair(r,bad)
    assert sum(flip_pair(q,r)==flip_pair(r,t) for t in product(range(8),repeat=3))==7
    assert not any(flip_pair(r,bad)==flip_pair(bad,t) for t in product(range(8),repeat=3))
    # Same tests without an edge, and same views with the wrong continuation.
    assert not flip_rows(q,q) and not flip_rows(bad,bad)
    assert flip_pair(q,r)!=flip_pair(r,r)
    # The three-cycle on distinct rows has a nontrivial, forced third table.
    orbit=[(1,2,4),(2,4,1),(4,1,2)]
    assert len({flip_pair(a,b) for a,b in zip(orbit,orbit[1:]+orbit[:1])})==1
    return dict(missing_cell=[q,r,bad],cycle=orbit)

def flip_checks(n):
    """All starting matrices and masks of individually possible flips.
    Aggregate tests depend only on the union of changes to cells, so each
    mask represents a whole collection of possible sets of outputs.
    """
    N=1<<(n*n)
    X=range(n)
    rows=[tuple((q>>(i*n))&((1<<n)-1) for i in X) for q in range(N)]
    cols=list(map(transpose,rows))
    views=list(map(both_views,rows))
    def single(r,i,j):
        v=r[i]
        return sum(1<<((k*n+j)*4*n + ((v>>j)&1)*2*n + 2*d + ((v>>d)&1))
                   for k in X if v==r[k] or not v&r[k] for d in X)
    width=4*n**3
    def menu(q):
        basis=[single(rows[q],i,j)|(single(cols[q],j,i)<<width) for i in X for j in X]
        records=[0]
        for b in basis:records+=[v|b for v in records]
        return records
    records=[menu(q) for q in range(N)]
    # Cross-check bit encoding against the literal test on every ordered pair.
    def encode(s):
        return sum(1<<((k*n+j)*4*n + a*2*n + 2*d + b) for k,j,a,d,b in s)
    by_test={}
    for q in range(N):
        for m,s in enumerate(records[q]):
            a,b=flip_pair(rows[q],rows[q^m])
            assert s==encode(a)|(encode(b)<<width)
            by_test.setdefault(s,{}).setdefault(q,[]).append(m)
    # R may be offered by Q precisely when all their differences belong to m.
    aggregate=actual=0
    for group in by_test.values():
        for q,ms in group.items():
            for r,ns in group.items():
                hits=sum((q^r)&m==q^r for m in ms)
                if hits:
                    assert views[q]==views[r]
                    aggregate+=hits*len(ns)
                    actual+=(q!=r)*hits*len(ns)
    # Group copies of equal rows or columns. In each changed block
    # a permitted submask must meet every row and column.
    def allowed_masks(r,mask):
        cells=[1<<i for i in range(n*n) if (mask>>i)&1]
        wanted=set()
        for bit in cells:
            i,j=divmod(bit.bit_length()-1,n)
            wanted.add(sum(1<<(k*n+j) for k in X if rows[r][i]==rows[r][k]))
            wanted.add(sum(1<<(i*n+k) for k in X if cols[r][j]==cols[r][k]))
        return {s for s in range(N) if not s&~mask and all(s&w for w in wanted)}
    pairs=one_step=extendable=ambiguous=0
    one_answer=rows_only=0
    one=sum(3<<((k*n+j)*4*n+2*n*a+2*j) for k,j,a in product(X,X,(0,1)))
    one|=one<<width
    row_mask=(1<<width)-1
    lookup={row:i for i,row in enumerate(rows)}
    for q,r in product(range(N),repeat=2):
        eq=records[q][q^r]^records[r][q^r]
        if views[q]!=views[r]:
            one_answer+=not eq&one
            rows_only+=not eq&row_mask
        answers=by_test[records[q][q^r]].get(r,[])
        assert bool(answers)==(views[q]==views[r])
        if not answers:continue
        pairs+=1
        one_step+=len(answers)
        ambiguous+=len(answers)>1
        expected=lookup[tuple(rows[r][rows[q].index(v)] for v in rows[r])]
        assert set(answers)==allowed_masks(r,r^expected)
        kept=[]
        for m in answers:
            s=r^m
            if s in by_test[records[r][m]]:kept.append(s)
        assert kept==[expected]
        extendable+=len(kept)
        if len(answers)>1:assert len(set(rows[q]))<n and len(set(cols[q]))<n
    return dict(n=n,tables=N,ordered_pairs=N*N,full_tests=aggregate,with_change=actual,
                repeatable_pairs=pairs,continuations=one_step,ambiguous_pairs=ambiguous,
                surviving=extendable,one_answer_false=one_answer,rows_only_false=rows_only)

def nine_views():
    """The link tables of RHNineTable.lean. Use arithmetic modulo three."""
    points=list(product(range(3),repeat=2))
    def twist(p):return tuple(-i%3 for i in p) if p[0]==p[1] else p
    def table(target,f):
        return tuple(sum(1<<j for j,q in enumerate(points)
                         if sum(a*b for a,b in zip(f(p),f(q)))%3==target) for p in points)
    q=table(1,lambda x:x)
    r=table(1,twist)
    q2=table(2,lambda x:x)
    r2=table(2,twist)
    axes=lambda a:tuple(tuple(i for i,w in enumerate(a) if w==v or not w&v) for v in a)
    assert axes(q)==axes(r) and both_views(q)!=both_views(r)
    assert all(x^y==u^v for x,y,u,v in zip(q,q2,r,r2))
    assert flip_pair(q,q2)!=flip_pair(r,r2)
    for a,b in ((q,q2),(r,r2)):
        assert len(set(a))==9 and transpose(a)==a
        views=both_views(a)
        # A replacement must have each reading at least once by self-visibility.
        # Its own reading at i has to come from the original view at i.
        allowed={s for s in product(*views[0]) if len(set(s))==9 and both_views(s)==views}
        assert allowed=={a,b}
        assert flip_pair(a,b)==flip_pair(b,a)
        qa=tuple(frozenset(i for i in range(9) if v>>i&1) for v in a)
        out=first_return(qa,links(qa,directions(qa)))
        assert any(res!=(t in qa[k]) for (x,k,t),res in out.items())
    i=points.index((1,0))
    j=points.index((1,1))
    assert (q[i]>>i)&(r[i]>>i)&(q[i]>>j)&1 and not (r[i]>>j)&1
    return dict(points=points,original=q,renamed=r,choices=2,
                flipped=sum((u^v).bit_count() for u,v in zip(q,q2)))


def one_moves(n,states):
    return {x:sum(i for i in (1<<j for j in range(n)) if x^i in states) for x in states}

def reaches_all(n,moves):
    todo=[next(iter(moves))]
    reached=set(todo)
    while todo:
        x=todo.pop()
        for j in range(n):
            i=1<<j
            if moves[x]&i and x^i not in reached:
                reached.add(x^i)
                todo.append(x^i)
    return len(reached)==len(moves)

def context_cases(n):
    """Induced undirected one-cell graphs, including isolated singletons."""
    observed=conditional=0
    space=range(1<<n)
    bits=[1<<j for j in range(n)]
    for mask in range(1,1<<len(space)):
        states={x for x in space if (1<<x)&mask}
        moves=one_moves(n,states)
        if not reaches_all(n,moves):continue
        observed+=1
        variable=sum(i for i in bits if any(x&i for x in states) and any(not x&i for x in states))
        missing=len(states)<(1<<variable.bit_count())
        can,blocked=[0,0],[0,0]
        effect=0
        for x,m in moves.items():
            can[1]|=m&x
            can[0]|=m&~x
            blocked[1]|=~m&x
            blocked[0]|=~m&~x
            for i in bits:
                if m&i:effect|=(m^moves[x^i])&~i
        conditional_bits=(can[0]&blocked[0])|(can[1]&blocked[1])
        assert can[0]==can[1]==variable
        assert conditional_bits==effect
        assert missing==bool(conditional_bits)
        conditional+=missing
    assert observed-conditional==3**n
    return dict(cells=n,domains=(1<<len(space))-1,connected=observed,
                singletons=1<<n,contextual=conditional,free=observed-conditional)

def pair_index(n):
    """Each positive pair has its own bit, including repetitions j=d."""
    def pairs(r,s):
        return sum(1<<(n*j+d) for j in range(n) if r&(1<<j) and not s&(1<<j)
                   for d in range(n) if r&(1<<d))
    return [[pairs(r,s) for s in range(1<<n)] for r in range(1<<n)]

def positive_data(v,needed):
    visible=tuple(tuple(i for i,b in enumerate(v) if b==a or not b&a) for a in v)
    def together(indices):
        t=0
        for i in indices:t|=needed[v[i]][0]
        return t
    return v,visible,tuple(map(together,visible))

def keeps_losses(q,r,needed):
    v,visible,_=q
    w,_,pairs=r
    return all(not (needed[v[i]][w[i]]&~pairs[k]) for k,seen in enumerate(visible) for i in seen)

def loss_cases(n):
    """Form the largest possible directed graph subject to the loss condition.
    Search for a path back through arbitrary other tables in this graph."""
    needed=pair_index(n)
    boards=list(product(range(1<<n),repeat=n))
    N=len(boards)
    indices=range(N)
    views=list(map(both_views,boards))
    data=[(positive_data(a,needed),positive_data(transpose(a),needed)) for a in boards]
    pairs=[(a[2],b[2]) for a,b in data]
    edges=[0]*N
    for i,(a,b) in enumerate(data):
        for j,(c,d) in enumerate(data):
            assert (pairs[i]==pairs[j])==(views[i]==views[j])
            if keeps_losses(a,c,needed) and keeps_losses(b,d,needed):edges[i]|=1<<j
    paths=edges.copy()
    for k in indices:
        for i in indices:
            if paths[i]&(1<<k):paths[i]|=paths[k]
    count=0
    for i in indices:
        for j in indices:
            recurrent=bool(edges[i]&(1<<j) and paths[j]&(1<<i))
            assert recurrent==(views[i]==views[j])
            if recurrent:
                count+=1
                assert i==j or sum((u^v).bit_count() for u,v in zip(boards[i],boards[j]))>=4
    return dict(side=n,ordered=N*N,retained=sum(e.bit_count() for e in edges),
                returnable=count,changed=count-N)

def context_examples():
    # B is high, C low. The middle edge is the only one changing C.
    controls={0:2,2:3,3:3,1:2}
    assert all(m&2 and bool(m&1)==bool(x&2) for x,m in controls.items())
    mixed=one_moves(4,set(range(1,15)))
    assert reaches_all(4,mixed)
    effects=set()
    for x,m in mixed.items():
        for i in (1,2,4,8):
            assert bool(m&i)==(0<(x&~i).bit_count()<3)
            if m&i:
                changed=m^mixed[x^i]
                assert changed and not changed&i
                for j in (1,2,4,8):
                    if changed&j:effects.add((i,j))
    assert len(effects)==12 and sum(m.bit_count() for m in mixed.values())==48
    assert mixed[3]&2 and mixed[1]&2
    needed=pair_index(2)
    assert not keeps_losses(positive_data((3,0),needed),positive_data((1,0),needed),needed)
    # Compare marginals even with multiplicities for both rows and columns.
    def counts(v,w):
        n=len(v)
        return tuple(tuple(sum(1 for i,b in enumerate(v) if (a==b or not a&b)
                        and (b>>j)&1==val and (not flip or ((b^w[i])>>j)&1))
                        for j,val,flip in product(range(n),range(2),range(2))) for a in v)
    q,r=(3,6,12,9),(6,3,9,12)
    for v,w in [(q,r),(transpose(q),transpose(r))]:
        assert sorted(zip(v,w))==sorted(zip(w,v))
        assert counts(v,w)==counts(w,v)
    assert (0,0,1,1,1) in flip_rows(q,r)-flip_rows(r,q)
    assert both_views(q)!=both_views(r)
    assert not keeps_losses(positive_data(q,pair_index(4)),positive_data(r,pair_index(4)),pair_index(4))
    # Same source and first step, two renewable continuations.
    a,b,c=(1,2,4),(2,4,1),(4,1,2)
    def losses(u,v):
        return tuple(frozenset(t for t in tests if t[2]==t[4]==1) for tests in flip_pair(u,v))
    assert len({losses(u,v) for u,v in [(a,b),(b,a),(b,c),(c,a)]})==1
    assert both_views(a)==both_views(b)==both_views(c)
    assert (0,1,0,0,1) in (flip_rows(a,b)&flip_rows(b,c))-flip_rows(b,a)
    return dict(mixed_states=len(mixed),directed_moves=sum(m.bit_count() for m in mixed.values()),
                influences=len(effects),separate_witnesses=[q,r],branches=[[a,b,a],[a,b,c,a]])

def main():
    names = re.findall(r'^theorem (\w+)',src,re.M)
    assert (base/'lean-check.txt').read_text().splitlines()==[f"'Renewal.{a}' does not depend on any axioms" for a in names]
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',src)
    selected=(base/'SelectedDistinction.lean').read_text()
    selected_names=re.findall(r'^theorem (\w+)',selected,re.M)
    assert selected_names==['same_destination','opposite_phases','output_and_admission',
                            'native_answers','native_orbits_separated','erase_orbit',
                            'matched_cycles','no_record_reader','full_test','equations_agree',
                            'no_prepared_test','phase_criterion','phase_report',
                            'profile_iff','condition_from_return','stored_phase_condition',
                            'packet_orbit_only_one','twice_packet','extra_calculation',
                            'whole_fields','coordinate_cross','no_invariant_representative',
                            'no_neutral_lift','empty_frame_example','phase_code',
                            'copy_code','copied_case','two_presentations',
                            'coordinate_sum','coordinate_iff','share_after',
                            'adjacent_exchange','axes_unitary','frame_first',
                            'to_axis','place_direction','two_frames',
                            'every_frame_iff_ray','first_step_fails_some_frame','no_diagonal_event',
                            'second_step_passes','second_not_whole',
                            'native_preserves_options','constants_commute','read_depends',
                            'switches','transport_product','negative_is_two',
                            'order_is_two','phase_fixed','outside_history',
                            'actual_changes','axes_transport','order_at_one_iff',
                            'after_four','forward_reflects','options_from_prior',
                            'successor_renames','intrinsic_options','change_second_iff',
                            'change_next_iff','changing_options','partner_equiv',
                            'partner_unique']
    assert (base/'selected-check.txt').read_text().splitlines()==[
        f"'FirstDistinction.{a}' " + ('does not depend on any axioms'
            if a in {'phase_code','two_presentations'}
            else 'depends on axioms: [propext, Classical.choice, Quot.sound]') for a in selected_names]
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b',selected)
    if '--sources' in sys.argv:
        snapshot=source_check()
        if '--compare' in sys.argv:assert snapshot==json.loads((base/'sources.json').read_text())
        else:(base/'sources.json').write_text(json.dumps(snapshot,indent=2)+'\n')
        print("Local predicate texts match. Recorded",len(snapshot),"source digests.")
    d=dict(theorems=len(names),source_sha256=hashfile(base/'Renewal.lean'),
           imported_theorems=len(selected_names),selected_sha256=hashfile(base/'SelectedDistinction.lean'),
           context_examples=context_examples(),
           context_cases=[context_cases(n) for n in range(1,5)],
           loss_cases=[loss_cases(n) for n in range(1,4)],
           reading_examples=reading_examples(),nine_views=nine_views(),
           flip_checks=[flip_checks(n) for n in range(1,4)],
           transport_cases=[transport_cases(n) for n in range(1,5)],
           view_changes=[view_changes(n) for n in range(1,5)],
           order_checks=order_checks(),six_cases=six_cases(),
           timing=[timing(m,n) for m,n in product(range(1,9),repeat=2)],
           domain_checks=domain_checks(),
           reuse_cases=[reuse_cases(n) for n in range(1,5)],
           restrictions=[restrictions(n) for n in range(1,7)],
           proposal_records=[proposal_records(n) for n in range(1,5)],
           continuations=[continuations(n) for n in range(1,5)],
           partial_patterns=[partial_patterns(n) for n in range(1,4)],
           finite_actions=[test_maps(n) for n in range(1,6)],
           tables=[scan(n) for n in range(2,7)],quantifier_example=order(),shared_changes=common_change())
    s=json.dumps(d,indent=2)+'\n'
    if '--compare' in sys.argv:assert s==(base/'results.json').read_text()
    else:(base/'results.json').write_text(s)
    for key,value in d.items():print(key,value)
if __name__=='__main__':main()
