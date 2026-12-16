"""Compare the three individual dependencies reached from historical theorem types."""
import collections, csv, gzip, sys
from pathlib import Path

root = Path(__file__).resolve().parent
def rows(name):
    return (s.split('\t') for s in gzip.decompress((root/(name+'.tsv.gz')).read_bytes()).decode().splitlines())

reverse = collections.defaultdict(set)
primitive = set()
for name,mod,axiom,deps in rows('fast-graph'):
    for child in deps.split():
        reverse[child].add(name)
    if axiom=='true': primitive.add(name)
assert primitive == {'propext','Classical.choice','Quot.sound'}
flags = ('propext','Quot.sound','Classical.choice')
def reaches(axiom):
    seen = set()
    todo = [axiom]
    while todo:
        n = todo.pop()
        if n not in seen:
            seen.add(n)
            todo.extend(reverse[n])
    return seen
reachable = [reaches(a) for a in flags]
with (root/'type-audit.tsv').open() as source:
    initial = {r['name']: r['finding'] for r in csv.DictReader(source,delimiter='\t')}
results = {}
for n,status,ds in rows('quick'):
    assert status=='found'
    deps=set(ds.split())
    hit=tuple(int(bool(deps & subset)) for subset in reachable)
    assert (initial[n]=='axiom_in_type') == any(hit)
    results[n]=hit
assert set(results)==set(initial)
out='name\t'+'\t'.join(flags)+'\n'+''.join(n+'\t'+'\t'.join(map(str,v))+'\n' for n,v in sorted(results.items()))
file=root/'axioms-by-type.tsv'
if '--save' in sys.argv: file.write_text(out)
assert out==file.read_text()
print(dict(zip(flags,map(sum,zip(*results.values())))))
print('Overlaps',sorted(collections.Counter(results.values()).items()))
