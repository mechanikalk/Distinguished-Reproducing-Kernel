"""Inspect original checked declaration types only, independent of proof bodies."""
from pathlib import Path
import csv, collections, gzip, hashlib, json, sys
import io, os
base=Path(__file__).resolve().parent.parent
saved=base/'history'
live='--live' in sys.argv
pending = {r['name']:r['class'] for r in csv.DictReader((base/'signature-check.tsv').open(),delimiter='\t')}
ledger = json.loads((base/'prior/coherence-history.json').read_bytes())['classes']
assert set(pending) == {k for k,v in ledger.items() if v.startswith('open_')}
assert len(pending) == 2435
def load(f):
    data=Path(f).read_text() if live else gzip.decompress((saved/(f+'.gz')).read_bytes()).decode()
    return [line.split('\t') for line in data.splitlines()]
if '--names' in sys.argv:
    Path('names.txt').write_text(''.join(k+'\n' for k in pending))
    sys.exit(0)
g = {n:(m,a,ds.split()) for n,m,a,ds in load('fast-graph.tsv')}
roots = {n:ds.split() for n,shape,ds in load('quick.tsv') if shape!='missing'}
assert roots.keys()==pending.keys()
assert set(d for ds in roots.values() for d in ds).issubset(g)
assert {n for n,(_,a,_) in g.items() if a=='true'} == {'Classical.choice','propext','Quot.sound'}
def paths(test):
    # Shortest paths from type constants to a declaration satisfying test.
    reverse = collections.defaultdict(list)
    for n,(_,_,ds) in g.items():
        for k in ds:
            reverse[k].append(n)
    q = collections.deque(sorted(n for n in g if test(n)))
    known = {n:[n] for n in q}
    while q:
        n=q.popleft()
        for m in sorted(reverse[n]):
            if m not in known:
                known[m]=[m]+known[n]
                q.append(m)
    return {n:min((known[k] for k in ds if k in known),key=len,default=[]) for n,ds in roots.items()}
ax=paths(lambda n:g[n][1]=='true')
ml=paths(lambda n:g[n][0].startswith('Mathlib.'))
nb=paths(lambda n:n in {'Nat','Bool'})
clean = {n for n in roots if not ax[n]}
assert len(clean)==155
if '--select' in sys.argv:
    Path('selected.txt').write_text(''.join(k+'\n' for k in sorted(clean)))
    sys.exit(0)
selected={n:s for n,s,_ in load('selected.tsv')}
assert clean == selected.keys()
assert not any(a=='true' for _,_,a,_ in load('selected-graph.tsv'))
assert collections.Counter(selected.values())=={'prop_eq':153,'other':2}
assert {n for n,s in selected.items() if s=='other'}=={'Concise.ConstructiveScope.complete','Concise.ConstructiveScope.derivation'}
counts=collections.Counter()
assert {d for _,_,ds in g.values() for d in ds} <= g.keys()
sg={n:(m,a,ds.split()) for n,m,a,ds in load('selected-graph.tsv')}
assert all(g[k][:2]==v[:2] and set(g[k][2])==set(v[2]) for k,v in sg.items())
assert {d for _,_,ds in sg.values() for d in ds} <= sg.keys()
assert all(set(ds.split())==set(roots[n]) and set(roots[n])<=sg.keys() for n,_,ds in load('selected.tsv'))
with io.StringIO() as f:
    print('name','old_class','old_status','finding','axiom_path','mathlib_path','nat_or_bool_path',sep='\t',file=f)
    for n in sorted(roots):
        if ax[n]: finding='axiom_in_type'
        elif selected[n]=='other': finding='scope_search'
        elif ml[n]: finding='prop_eq_mathlib'
        elif nb[n]: finding='prop_eq_nat_bool'
        else: finding='prop_eq_strict'
        counts[finding]+=1
        print(n,pending[n],ledger[n],finding,*[' -> '.join(x[n]) for x in (ax,ml,nb)],sep='\t',file=f)
    result=f.getvalue()
if live:
    # Tied paths may depend on the order of the freshly loaded type constants.
    def findings(data):
        return [row.split('\t')[:4] for row in data.splitlines()]
    assert findings(result)==findings((saved/'type-audit.tsv').read_text())
else:
    assert (saved/'type-audit.tsv').read_text()==result
assert counts=={'axiom_in_type':2280,'scope_search':2,'prop_eq_mathlib':75,'prop_eq_nat_bool':61,'prop_eq_strict':17}
print('Checked', len(roots), 'historical names,',len(g),'transitive declarations')
for key in sorted(counts):
    print(key,counts[key])
