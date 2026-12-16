"""Verify source assembly, saved replay logs, proof dependencies and historical paths."""
from collections import defaultdict, deque
import io
import zipfile
from replay_swap import (ROOT, NS, CAL, MIRRORS, OLD, SUPPORT, gzip, json, re, require,
    sha, assemble, read)

ARCHIVE = '7abd017f27dab42f13b09b6352c9fc9186e70b2c163511dfed79669c015482ee'
GRAPH = '4c71e7c7ff4bc2e078744dc1f2a1179e1563ea2f1660859d43f0f87f2d7058cc'
FILES = ('Swap.lean Historical.lean Audit.lean README.md front.txt.gz '
         'replay_swap.py check_swap.py history-audit.json history-replay.log '
         'swap-audit.json swap-replay.log paths.json').split()
HELPERS = [m for _,m in MIRRORS[:3]]
QUOTIENT = {'Quot','Quot.lift','Quot.mk','Quot.ind'}
FORBIDDEN = {'Classical.choice','funext','Quot.sound','propext','sorryAx','lcProof'}
def historyPaths():
    b=(ROOT.parent/'ReturnBall.zip').read_bytes()
    require(sha(b)==ARCHIVE,'archive')
    frontend='work-intrinsic-dual-chart/types/types-input.txt'
    target='work-intrinsic-pair-expansion/types/types-graph.gz'
    support=None
    for i in range(56):
        with zipfile.ZipFile(io.BytesIO(b)) as z:
            if i==0:
                classes=json.loads(z.read('work-intrinsic-return-ball-span/ball-history.json'))['classes']
            if frontend in z.namelist():
                support=sha(z.read(frontend))
            if i==55:
                compressed=z.read(target)
                break
            children=[n for n in z.namelist() if n.count('/')==1 and n.endswith('.zip')]
            require(len(children)==1, 'predecessor '+str(i))
            b=z.read(children[0])
    require(support==SUPPORT and sha(compressed)==GRAPH,'historical inputs')
    names={n for n,k in classes.items() if k=='open_types'}
    require(len(names)==2271 and set(OLD)<=names,'historical roots')
    data={}
    roots={}
    for line in gzip.decompress(compressed).decode().splitlines():
        if line.startswith('EDGE '):
            n,k,deps,_=json.loads(line[5:])
            data[n]={m for m,ty in deps if k!='theorem' or ty}
        elif line.startswith('ROOT '):
            n,deps=json.loads(line[5:])
            if n in names:
                roots[n]=set(deps)
    require(len(data)==45393 and roots.keys()==names,'graph coverage')
    data.update(roots)
    reverse=defaultdict(set)
    for n,ref in data.items():
        for d in ref:
            reverse[d].add(n)
    routes={}
    for end in HELPERS:
        paths={end:[end]}
        pending=deque([end])
        while pending:
            n=pending.popleft()
            for d in sorted(reverse[n]):
                if d not in paths:
                    pending.append(d)
                    paths[d]=[d]+paths[n]
        routes[end]={n:paths[n] for n in sorted(names&paths.keys())}
    return dict(archive=ARCHIVE,graph=GRAPH,root_count=len(names),paths=routes)
def check(history):
    prefix='history' if history else 'swap'
    source,roots=assemble(history)
    data=json.loads(read(prefix+'-audit.json'))
    proofCount=sum(k=='theorem' for k in roots.values())
    expected=(30,21) if history else (16,10)
    require((len(roots),proofCount)==expected,'named results')
    require(data['historical']==history and data['input_sha256']==sha(source.encode())
        and data['lean'].startswith('Lean (version 4.29.1,'),'input evidence')
    require(data['comparisons']==([list(p) for p in MIRRORS] if history else [])
        and not data['newly_proved'],'historical scope')
    require(data['trust']==data['imports']==0 and data['literal_rejected']==
        [NS+'Swap',NS+'Prefixed'],'kernel and controls')
    require([r['name'] for r in data['rows']]==list(roots) and all(
        r['kind']==roots[r['name']] and r['type'] and not r['axioms']
        and r['corrupt_rejected']==(r['kind']=='theorem') for r in data['rows']),'root scans')
    deps={n:set(ds) for n,k,ds in data['entries']}
    kind={n:k for n,k,ds in data['entries']}
    extra=set(data['generated'])
    require(len(deps)==len(data['entries']) and not extra.intersection(deps) and
            len(extra)==len(data['generated']) and data['checked']==len(deps)+len(extra)
            and all(re.search(r'\.rec(?:_\d+)?$',n) for n in extra),'kernel size')
    require(all(ds<=deps.keys() for ds in deps.values()),'closure')
    require(not (deps.keys() & (FORBIDDEN|{m for _,m in MIRRORS})) and not
        (set(kind.values())-{'definition','inductive','constructor','theorem','recursor','quotient','opaque'})
        and {n for n,k in kind.items() if k=='quotient'}==QUOTIENT,'forbidden declarations')
    require(all(kind[n]==k for n,k in roots.items()),'root declarations')
    def walk(seed):
        reached=set()
        todo=list(seed)
        while todo:
            n=todo.pop()
            if n not in reached:
                reached.add(n)
                todo.extend(deps[n])
        return reached
    require(walk(roots)==deps.keys(),'unreached declarations')
    for k in ('permRowsIff','rowsIff'):
        require(not (walk([NS+k]) & QUOTIENT),'quotient dependency in '+k)
    require(QUOTIENT<=walk([NS+'swapExt']) and NS+'classExt' in walk([NS+'prefixedExt']),
            'swap proof')
    opaque={n for n,k in kind.items() if k=='opaque'}
    if history:
        require(len(opaque)==2 and all(n.startswith('Real.wrapped._@.Mathlib.Data.Real.Basic.') for n in opaque),
                'historical opaque wrappers')
        require(len(data['repairs'])==len(dict(data['repairs']))==72 and
                all(n in deps and m in deps[n] and kind[n]==kind[m]=='theorem'
                    for n,m in data['repairs']),'historical repairs')
        for n in ('assignment','frame','returned','tail','inversion','eight'):
            require(NS+'swapExt' in walk([NS+n]),'missing antecedent')
        require({NS+'helperExt',CAL+'residualReduction',CAL+'directComplex'}<=walk([NS+'helperEight']),
                'eight targets')
    else:
        require(not data['repairs'] and not opaque and len(deps)==93 and len(extra)==5,
                'core counts')
    raw='' if history else ''.join("'"+n+"' does not depend on any axioms\n" for n in roots)
    raw+=f"{len(roots)} declarations, {data['checked']} checked in a fresh kernel, {len(data['comparisons'])} historical comparisons.\n"
    require(raw==read(prefix+'-replay.log'),'replay log')
    print(prefix,raw.splitlines()[-1])

def validate():
    for file in ['Swap.lean','Historical.lean']:
        text=read(file)
        require(not re.search(r'^\s*import |\b(?:sorry|admit|axiom|unsafe|partial|native_decide)\b',
                           text,re.M),file+' imports or unsafe syntax')
    check(False)
    check(True)
    out=json.loads(read('paths.json'))
    require(out['root_count']==2271 and out['archive']==ARCHIVE and out['graph']==GRAPH,
           'paths metadata')
    routes=out['paths']
    require(set(routes)==set(HELPERS) and [len(routes[k]) for k in HELPERS]==[440,13,393] and
            len(set().union(*routes.values()))==442,'survey size')
    for end,nodes in routes.items():
        require(all(p[0]==n and p[-1]==end and len(set(p))==len(p) for n,p in nodes.items()),
                'paths '+end)
    if (ROOT.parent/'ReturnBall.zip').exists():
        require(historyPaths()==out,'historical graph')
        print('Recomputed paths for 442 historical signatures using ReturnBall.zip.')
    else:
        print('Checked saved paths for 442 historical signatures without reconstructing the predecessor graph.')
    require(''.join(sha((ROOT/f).read_bytes())+'  '+f+'\n' for f in sorted(FILES))==read('SHA256SUMS'),'manifest')
    print('Offline checks passed. No newly credited historical statements.')

if __name__=='__main__':
    validate()
