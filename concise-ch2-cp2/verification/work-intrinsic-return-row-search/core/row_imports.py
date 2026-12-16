"""Source-level import traversal. Stop at the installed Lean and Init modules."""
from pathlib import Path
import re
from prepare import HERE, PROJECT, require, sha

EXTRA=HERE.parent/'lean_path.txt'

def modules():
    paths=[Path(s) for s in EXTRA.read_text().strip().split(':')]
    local={p.stem:p for p in HERE.glob('*.lean')}
    index=dict(local)
    for root in [HERE.parent,*paths,PROJECT/'Joint']:
        if not root.is_relative_to(PROJECT/'verification') and root!=PROJECT/'Joint':continue
        for f in root.glob('*.lean'):index.setdefault(f.stem,f)
    def source(n):
        if n in index:return index[n]
        f=Path(n.replace('.','/')+'.lean')
        return next((p/f for p in paths if p.is_relative_to(PROJECT/'verification') and (p/f).is_file()),PROJECT/f)
    graph={}
    todo=list(local)
    while todo:
        n=todo.pop()
        if n in graph or n.split('.')[0] in {'Init','Lean','Std'}:continue
        p=source(n)
        require(p.is_file(),f'No source for {n}')
        data=p.read_bytes()
        deps=re.findall(r'^(?:(?:public|private|meta) )*import +([a-zA-Z_][.\w]*)',data.decode(),re.M)
        graph[n]=(str(p.relative_to(PROJECT)),sha(data),deps)
        todo.extend(deps)
    return graph

def reachable(g,n):
    todo=[n];seen=set()
    while todo:
        name=todo.pop()
        if name in seen:continue
        seen.add(name)
        if name in g:todo.extend(g[name][2])
    return seen

if __name__=='__main__':
    g=modules()
    for n in ('Certificate','CubicData','RowProduct','RowMeaning','RowCircuit','RowCertificates','RowExample','Contact'):
        deps=reachable(g,n)
        print(n,len(deps),sorted(deps-set(g)))
    print('Project modules',len(g))
    print([n for n in g if n.startswith('Concise.')])
