import gzip, json, re, io, zipfile, os, subprocess, hashlib
from pathlib import Path
from collections import Counter, defaultdict, deque
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
VERIFICATION=ROOT.parent
BASE=VERIFICATION.parent
UP=VERIFICATION/'work-intrinsic-script-limits'
LEAN=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
PAIR='41882d44274fba619c3ca3753d7ee88e9573ba3c204c9c594d6ff3efc1cdcab6'
LOCAL='5c1cbe3b61832c5c291318587832b7eb61ccadf34a9638a6096b4351aafbb44d'
MOTION='83e88c6764fad687130ceaec9ab4936bb33ac20f6234b7acd53fe7d4a84b9714'
PAIRED='2d3661bd9a689651d0e9026d1630a5b4c9b879f705cb280d2e6b4d082b1f8e41'

def sha(data): return hashlib.sha256(data).hexdigest()
def require(ok,message):
    if not ok: raise ValueError(message)
def dump(data): return json.dumps(data,ensure_ascii=False,indent=1)+'\n'

ROWS='e7b4b42cb4edf66ef773ce1f2290af4b8ab94fce48ecc7073129ccee36b1baed'
PIN='6fd303bef3dc9b263f00aa04a99957f6a8781139a0d911f9a9aa1e335e649f40'
TRK='7ad34dfdd735764f382c9fe1f60950ac4214f40b02cef60c32a726b76c5e1824'
BIN='7ef539997e37d2c8c6b018d14400785bf84a7cab2f92d677911d96a2e057f585'
REL='9f0ff01d22d2df833721a2642e5b3cc47a8456fa29f50ed8a80649bea06386ce'
OBS='1a810a2eb226e8c1425072a6e8b1f67675b345518110b102cf71cf6fc07ab0bd'
STATE='b3d79663c057511e5f663ccfad45c394d8721ef7d550f7de31e00924a576f51d'
GROWTH='5fa1c19a584ae02d6d2ec02314d6dc8d1965d9c5ac36766aec9fa622108ad87b'
SOLE='Concise.CompatibleLogic.coordinateSubspace_empty._simp_1_3'
RADIAL='0ae5308be90123af84bfe5f26e1cf7b17a95bf11736af665963ff9eab0569671'
CHART='f4cceae4c23bbb4734f560631fca7345a974d37a0e7b3a8f2fab6c10e325e36e'
def baseline():
    current=(ROOT/'DualChart.zip').read_bytes()
    require(sha(current)==CHART,'dual archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        current=z.read('work-intrinsic-dual-chart/RadialGrowth.zip')
        earlier=json.loads(z.read('work-intrinsic-dual-chart/types/types-audit.json'))

    require(sha(current)==RADIAL,'radial growth archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        current=z.read('work-intrinsic-radial-growth/IntrinsicRows.zip')
        previous_recovery=json.loads(z.read('work-intrinsic-radial-growth/recovery/recovery-audit.json'))
    require(sha(current)==ROWS,'rows archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        prefix='work-intrinsic-row-recovery/'
        current=z.read(prefix+'SymmetryCore.zip')
        prior=json.loads(z.read(prefix+'numbers/numbers-audit.json'))
        ledger_now=json.loads(z.read(prefix+'rows-history.json'))
    require(sha(current)==PIN,'symmetry core archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        prefix='work-intrinsic-symmetry-core/'
        current=z.read(prefix+'SymmetryTrack.zip')
        supply=json.loads(z.read(prefix+'support/support-audit.json'))
        scripts_new={'support/'+f:z.read(prefix+'support/'+f).decode() for f in supply['sources'] if f.endswith('.lean')}
        core=json.loads(z.read(prefix+'core-history.json'))
    require(sha(current)==TRK,'symmetry track archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        prefix='work-intrinsic-symmetry-track/'
        current=z.read(prefix+'BinaryReturn.zip')
        scalars=json.loads(z.read(prefix+'scalars/scalars-audit.json'))
        files={f:z.read(prefix+'scalars/'+f).decode() for f in scalars['sources'] if f.endswith('.lean')}
        track=json.loads(z.read(prefix+'track-history.json'))
    require(sha(current)==BIN,'binary return archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        prefix='work-intrinsic-binary-return/'
        current=z.read(prefix+'RelationalSymmetry.zip')
        numbers=json.loads(z.read(prefix+'numbers/numbers-audit.json'))
        more={f:z.read(prefix+'numbers/'+f).decode() for f in numbers['sources'] if f.endswith('.lean')}
        binary=json.loads(z.read(prefix+'binary-history.json'))
    require(sha(current)==REL,'relational symmetry archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        prefix='work-intrinsic-relational-symmetry/'
        current=z.read(prefix+'ObservedReturn.zip')
        parent=json.loads(z.read(prefix+'arith/arith-audit.json'))
        scripts={f:z.read(prefix+'arith/'+f).decode() for f in parent['sources'] if f.endswith('.lean')}
        ledger=json.loads(z.read(prefix+'relational-history.json'))
    require(sha(current)==OBS,'observed return archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        base='work-intrinsic-observed-return/'
        state=z.read(base+'StateExtension.zip')
        oldScope=json.loads(z.read(base+'frontier/frontier-audit.json'))['selection']
        observed=json.loads(z.read(base+'observed-history.json'))
    require(sha(state)==STATE,'state extension archive')
    with zipfile.ZipFile(io.BytesIO(state)) as z:
        prefix='work-intrinsic-state-extension/'
        current=z.read(prefix+'GrowthClosure.zip')
        partition=json.loads(z.read(prefix+'state-history.json'))
        reach=json.loads(gzip.decompress(z.read(prefix+'quotient/quotient-paths.json.gz')))
        boundary=z.read(prefix+'quotient/Boundary.lean').decode()
        test=z.read(prefix+'quotient/boundary-input.txt').decode()
    require(sha(current)==GROWTH,'growth closure archive')
    require(len(reach['frontier'])==386 and all(partition['classes'][n]=='open_types' for n in reach['frontier']),'386 cases')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        prefix='work-intrinsic-growth-closure/'
        history=json.loads(z.read(prefix+'closure-history.json'))
        pair=z.read(prefix+'PairExpansion.zip')
    require(sha(pair)==PAIR,'pair expansion archive')

    with zipfile.ZipFile(io.BytesIO(pair)) as z:
        def base(name): return z.read('work-intrinsic-pair-expansion/'+name)
        current=base('LocalReturn.zip')
        graph=base('types/types-graph.gz')
        blockers=json.loads(base('types/types-blockers.json'))
    require(sha(current)==LOCAL,'local return archive')
    with zipfile.ZipFile(io.BytesIO(current)) as z:
        m=z.read('work-intrinsic-local-return/MotionFrame.zip')
    require(sha(m)==MOTION,'motion frame archive')
    with zipfile.ZipFile(io.BytesIO(m)) as z:
        cubic=z.read('work-intrinsic-motion-frame/replace/Cubic.lean').decode()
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
    targets=sorted(n for n,k in history['classes'].items() if k=='open_types')
    require(len(targets)==2335 and set(targets)<=set(names),'open type inventory')
    return dict(earlier=earlier,previous_recovery=previous_recovery,prior=prior,ledger_now=ledger_now,supply=supply,scalars=scalars,numbers=numbers,parent=parent,scripts={**scripts,**more,**files,**scripts_new},ledger=core,previous=oldScope,observed=observed,reach=reach,test=test,boundary=boundary,partition=partition,history=history,graph=graph,blockers=blockers,targets=targets,template=template,replay=replay,pins=pins,names=names,old=old,rows=rows,excluded=excluded)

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
        print(ret.stdout[:4200])
    ret.check_returncode()
    return ret.stdout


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
