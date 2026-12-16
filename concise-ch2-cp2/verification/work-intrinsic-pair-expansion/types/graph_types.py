import json, re, io, zipfile, os, subprocess, hashlib
from pathlib import Path
from collections import Counter, defaultdict, deque
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
VERIFICATION=ROOT.parent
BASE=VERIFICATION.parent
UP=VERIFICATION/'work-intrinsic-script-limits'
LEAN=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
PIN='5c1cbe3b61832c5c291318587832b7eb61ccadf34a9638a6096b4351aafbb44d'
MOTION='83e88c6764fad687130ceaec9ab4936bb33ac20f6234b7acd53fe7d4a84b9714'
PAIRED='2d3661bd9a689651d0e9026d1630a5b4c9b879f705cb280d2e6b4d082b1f8e41'

def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok,message):
    if not ok: raise ValueError(message)
def dump(data): return json.dumps(data,ensure_ascii=False,indent=1)+'\n'

def baseline():
    current=(ROOT/'LocalReturn.zip').read_bytes()
    require(sha(current)==PIN,'local return archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        m=z.read('work-intrinsic-local-return/MotionFrame.zip')
    require(sha(m)==MOTION,'motion frame archive')
    with zipfile.ZipFile(io.BytesIO(m)) as z:
        paired=z.read('work-intrinsic-motion-frame/PairedRecovery.zip')
    require(sha(paired)==PAIRED,'paired recovery archive')
    with zipfile.ZipFile(io.BytesIO(paired)) as z:
        def read(path): return z.read('work-intrinsic-paired-recovery/'+path)
        pins=json.loads(read('legacy/legacy-pins.json'))
        require(sha(read('energy/energy-input.txt'))==pins.pop('../energy/energy-input.txt'),'prior input')
        old=json.loads(read('remaining-axioms.json'))['rows']
        rows=json.loads(read('candidates.json'))['residual']
        template=read('remaining-template.txt').decode()
        replay=read('legacy/legacy-input.txt').decode()
        excluded=read('forbidden.txt').decode().split()
    names=sorted(n for n,r in old.items() if r['type'])
    require(len(old)==2718 and len(names)==2416,'prior count')
    require(all(sorted(old[n]['full'])==rows[n]['axioms'] for n in names),'historical rows')
    return dict(template=template,replay=replay,pins=pins,names=names,old=old,rows=rows,excluded=excluded)

def graph_source(p):
    names=p['names']
    body=p['template'].split('  let graph := buildGraph env roots')[0]
    probes='\n'.join('private abbrev ResidualName.probe'+str(i)+' := @'+n
                     for i,n in enumerate(names) if re.search(r'\.(eq_\w+|congr_simp)$',n))
    body=body.replace('NAMES',' '.join(names)).replace('CAPPERS',probes)
    body+="""
  let mut references := #[]
  for n in roots do
    let some (.thmInfo u) := env.checked.get.find? n | throwError "Missing root {n}"
    let d := u.type.getUsedConstants.qsort Name.lt
    references := references ++ d
    IO.println ("ROOT " ++ (toJson #[toJson n.toString, toJson (d.map Name.toString)]).compress)
  let graph := buildGraph env references
  let result := collectAll graph
  for n in graph.names.qsort Name.lt do
    let some c := env.checked.get.find? n | throwError "Missing dependency {n}"
    let node := direct env n
    let typeDeps := c.type.getUsedConstants
    let edges := node.dependencies.toList.eraseDups.toArray.qsort Name.lt
    let deps := edges.map fun e => toJson #[toJson e.toString,toJson (typeDeps.contains e)]
    let row := toJson #[toJson n.toString,toJson node.kind,toJson deps,toJson ((sorted result n).map Name.toString)]
    IO.println ("EDGE " ++ row.compress)
"""
    return body

def run(src,prior):
    for path,digest in prior['pins'].items():
        require(sha((HERE/path).read_bytes())==digest,'historical pin '+path)
    old=json.loads((VERIFICATION/'concise-audit.json').read_bytes())
    for path,digest in old['source_sha256'].items():
        require(sha((BASE/path).read_bytes())==digest,'prior source '+path)
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    libs=[BASE/'.lake/build/lib/lean']
    libs+=[d/'.lake/build/lib/lean' for d in sorted((BASE/'.lake/packages').iterdir())
           if (d/'.lake/build/lib/lean').is_dir()]
    paths=[str(p) for p in libs]+[str(UP),(UP/'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(LEAN),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(paths))
    ret=subprocess.run([str(LEAN/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],
                       input=src,cwd=UP,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode:
        print('\n'.join(x for x in ret.stdout.splitlines() if 'error' in x)[:2100])
        print(ret.stdout[-2000:])
    ret.check_returncode()
    return ret.stdout



def parse(out):
    edges,roots={},{}
    for line in out.splitlines():
        if line.startswith('EDGE '):
            n,k,ds,axes=json.loads(line[5:])
            require(n not in edges,n)
            edges[n]=(k,dict(ds),sorted(axes))
        elif line.startswith('ROOT '):
            n,ds=json.loads(line[5:])
            require(n not in roots,n)
            roots[n]=ds
        else: raise ValueError(line[:200])
    return edges,roots

def propagate(d,cuts=()):
    cuts=set(cuts)
    rev=defaultdict(set)
    have={n:set() for n in d}
    for n,(k,ds,axes) in d.items():
        for m,isTy in ds.items():
            if n not in cuts or isTy: rev[m].add(n)
    for n,(k,ds,axes) in d.items():
        if k!='axiom': continue
        pending=[n]
        for m in pending:
            if n in have[m]: continue
            have[m].add(n)
            pending.extend(rev[m])
    return have

def masks(d,r,cuts=()):
    have=propagate(d,cuts)
    return {n:sorted(set().union(*(have[m] for m in ds))) for n,ds in r.items()}

def propagate(d,cuts=()):
    rev=defaultdict(set)
    have={n:set() for n in d}
    for n,(k,ds,axes) in d.items():
        for m,isTy in ds.items():
            if n not in cuts or isTy: rev[m].add(n)
    for n,(k,ds,axes) in d.items():
        if k!='axiom': continue
        pending=[n]
        for m in pending:
            if n in have[m]: continue
            have[m].add(n)
            pending.extend(rev[m])
    return have

def masks(d,r,cuts=()):
    have=propagate(d,cuts)
    return {n:sorted(set().union(*(have[m] for m in ds))) for n,ds in r.items()}

AX=('Classical.choice','Quot.sound','propext')

def analyze(p,raw,cuts,historical):
    d,r=parse(raw)
    require(set(r)==set(p['names']) and len(d)==45393,'all type dependencies')
    require(sum(len(ds) for _,ds,_ in d.values())==1005413,'graph edges')
    require({n for n,(k,ds,_) in d.items() if k=='axiom'}==set(AX),'graph axioms')
    require(not any(k=='missing' for k,_,_ in d.values()),'unidentified dependencies')
    clean=masks(d,r,cuts)
    proofless=masks(d,r,{n for n in d if d[n][0]=='theorem'})
    require({n for n in clean if not clean[n]}==set(historical),'repaired type selection')
    reverse=defaultdict(list)
    for n,(kind,ds,_) in d.items():
        for dep in ds:
            require(dep in d,'missing '+dep)
            reverse[dep].append(n)
    via={}
    for ax in AX:
        steps={ax:[ax]}
        queue=[ax]
        for m in queue:
            for n in reverse[m]:
                if n in steps: continue
                steps[n]=[n]+steps[m]
                queue.append(n)
        via[ax]=steps
    for n,(k,_,axes) in d.items():
        require(axes==[a for a in AX if n in via[a]],n)
    rows={}
    for n in sorted(r):
        first={m:d[m][2] for m in sorted(r[n]) if d[m][2]}
        paths={}
        for a in AX:
            options=[via[a][m] for m in first if m in via[a]]
            if options: paths[a]=min(options,key=lambda path:(len(path),path))
        require(sorted(paths)==sorted(p['old'][n]['type']),n)
        rows[n]=dict(first=first,paths=paths,after=clean[n],withoutTheoremBodies=proofless[n])
    return rows

