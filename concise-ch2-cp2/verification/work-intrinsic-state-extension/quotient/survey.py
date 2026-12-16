from archive import *
import gzip
AX=('Classical.choice','Quot.sound','propext')
QUOT=('Quot','Quot.ind','Quot.lift','Quot.mk')
CAU='CauSeq.equiv._proof_1'
MULTI=('Multiset.Nodup._proof_1','Multiset.Mem._proof_1','Multiset.cons._proof_1',
       'Multiset.ndunion._proof_1','Multiset.erase._proof_1')
SUPPORT=(CAU,'Rat.add_assoc')+MULTI
ENDS=AX+QUOT+SUPPORT

def graph(p):
    edges,roots={},{}
    for line in gzip.decompress(p['graph']).decode().splitlines():
        if line.startswith('EDGE '):
            n,k,ds,axes=json.loads(line[5:])
            require(n not in edges,n)
            edges[n]=(k,dict(ds),sorted(axes))
        elif line.startswith('ROOT '):
            n,ds=json.loads(line[5:])
            require(n not in roots,n)
            roots[n]=sorted(set(ds))
        elif line.strip():
            raise ValueError('unexpected graph output '+line[:36])
    require(set(roots)==set(p['names']) and len(edges)==45393 and sum(len(ds) for _,ds,_ in edges.values())==1005413,'graph inventory')
    require({n for n,(k,ds,_) in edges.items() if k=='axiom'}==set(AX),'axiom kinds')
    require({n for n,(k,ds,_) in edges.items() if k=='quotient'}==set(QUOT),'quotient kinds')
    return edges,{n:roots[n] for n in p['targets']}

def backpaths(edges,cuts,ends=ENDS):
    rev=defaultdict(list)
    for n,(kind,ds,_) in edges.items():
        for dep,isTy in ds.items():
            if isTy or n not in cuts: rev[dep].append(n)
    via={}
    for a in ends:
        steps={a:[a]}
        queue=[a]
        for m in queue:
            for n in rev[m]:
                if n in steps: continue
                steps[n]=[n]+steps[m]
                queue.append(n)
        via[a]=steps
    return via

def rootpaths(roots,via):
    paths={}
    for n,ds in roots.items():
        row={}
        for a in via:
            options=[via[a][m] for m in ds if m in via[a]]
            if options: row[a]=min(options,key=lambda path:(len(path),path))
        paths[n]=row
    return paths

def subsets(rows,ends):
    return {a:sorted(n for n,row in rows.items() if a in row) for a in ends}

def report(p,d,r):
    cuts={n for n,(kind,_,_) in d.items() if kind=='theorem'}
    original=rootpaths(r,backpaths(d,set(),AX))
    current=rootpaths(r,backpaths(d,cuts))
    for n,routes in current.items():
        require(set(original[n])==set(p['old'][n]['type']),n+' original axes')
        require(set(routes)&set(AX)==set(p['blockers'][n]['withoutTheoremBodies']),n+' structural axes')
    require({n for n in current if not set(current[n])&set(QUOT)}=={SOLE},'sole nonquotient')
    groups=Counter(tuple(a for a in AX+QUOT if a in row) for row in current.values())
    require(groups=={('Classical.choice','Quot','Quot.lift','Quot.mk'):1438,
                     ('Classical.choice','Quot.sound','Quot','Quot.lift','Quot.mk'):501,
                     ('Quot','Quot.lift','Quot.mk'):313, ('Quot','Quot.mk'):55,
                     ('Quot',):18, ('Quot.sound','Quot','Quot.lift','Quot.mk'):9, ():1},'structural groups')
    frontier={n:row for n,row in current.items() if n!=SOLE and not set(row)&set(AX)}
    require(len(frontier)==386 and all(CAU in row or MULTI[0] in row for row in frontier.values()),'frontier')
    headsets={}
    for n,row in frontier.items():
        pending=r[n].copy()
        seen=set()
        oblig=[]
        for m in pending:
            if m in seen: continue
            seen.add(m)
            kind,edges,axes=d[m]
            if kind=='theorem' and axes: oblig.append(m)
            pending.extend(v for v,isType in edges.items() if kind!='theorem' or isType)
        headsets[n]=sorted(oblig)
    core=sorted(set.intersection(*(set(vals) for n,vals in headsets.items() if CAU in frontier[n])))
    require('Rat.add_assoc' in core and CAU in core,'Cauchy support')
    # Count all immediate uses of each axiom after deleting theorem bodies,
    # even if that edge is not on a selected shortest path.
    gate={}
    for ax in AX:
        choices=[n for n,(k,ds,_) in d.items() if ax in ds and (n not in cuts or ds[ax])]
        reachable=subsets(rootpaths(r,backpaths(d,cuts,choices)),choices)
        reachable['direct']=[n for n in r if ax in r[n]]
        gate[ax]={m:v for m,v in reachable.items() if v}
        require(set().union(*map(set,gate[ax].values()))=={n for n in current if ax in current[n]},
                'direct axiom dependencies')
    byEnd=subsets(current,ENDS)
    orig=subsets(original,AX)
    flags={n:'+'.join(k for k in (CAU, MULTI[0]) if k in row) for n,row in frontier.items()}
    require(Counter(flags.values())=={CAU:332,MULTI[0]:16,CAU+'+'+MULTI[0]:38},'frontier partition')
    return dict(parent=PIN,original=orig,immediate_axiom_uses=gate,without_theorem_bodies=byEnd,
        counts={a:len(ns) for a,ns in byEnd.items()},groups={'+'.join(k) or 'none':v for k,v in groups.items()},
        frontier=flags,frontier_proofs=headsets,common_cauchy_proofs=core,
        paths=current)

def encode(report):
    return gzip.compress(json.dumps(report,ensure_ascii=False,separators=(',',':'),sort_keys=True).encode(),mtime=0)

if __name__=='__main__':
    p=baseline()
    d,r=graph(p)
    obj=report(p,d,r)
    (HERE/'quotient-paths.json.gz').write_bytes(encode(obj))
    print('Common Cauchy proof dependencies:',len(obj['common_cauchy_proofs']))
    print('Former counts:',{a:len(s) for a,s in obj['original'].items()})
    print('Structural counts:',obj['counts'])

