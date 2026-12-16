"""Rebuild the phase selection and growth over a sealed compact return extension."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/'work-intrinsic-contact-recovery'
EARLIER = HERE.parent/'work-intrinsic-return-energy'
THERMAL = HERE.parent/'work-intrinsic-temperature-return'
HISTORY = HERE.parent/'work-intrinsic-retained-state'
RANGE = HERE.parent/'work-intrinsic-comparison-range'
CYCLE = HERE.parent/'work-intrinsic-product-cycle'
PREV = HERE.parent/'work-intrinsic-six-phase'
sys.path.insert(0, str(BASE))
from build import LEAN, SYS, load, save, sha, require

PARENT = 'd214899d363614d041e46665bf6f1ad437cae1289abf17bc40b1d28ada336fcf'
PRIOR = ['SixOrbit','EscapeSquares','EscapeCone']
MODULES = ["GrowthFraction","GrowthBound","GrowthTower","GrowthRational","GrowthTwist","GrowthModel","GrowthSymmetry","GrowthRead","GrowthRoots","GrowthStabilizer","GrowthTransfer","GrowthRay","GrowthBoost","GrowthCompact","GrowthMotions","GrowthField","GrowthCoordinates","GrowthSelection","GrowthTransport","GrowthLift","GrowthDirect","GrowthExact","GrowthCells","GrowthExamples"]
OWN = MODULES
SEAL = '7fb2393e028e1d0d2f6b5ebd06bda077ddb5288c6ec96d9163e212bf7b3a02c4'
REPORT = HERE/'growth-audit.json'
PROOF = HERE/'Growth.proof.gz'

def supplier(m):
    return (HERE.parent/'work-intrinsic-escape' if m.startswith('Escape') else PREV)/(m+'.olean')

def names():
    sources = {}
    for m in MODULES:
        path = []
        for line, s in enumerate((HERE/(m+'.lean')).read_text().splitlines(),1):
            if s.startswith('namespace '):
                path.append(s.split()[1])
            elif s.startswith('end ') and path and s.split()[1] == path[-1]:
                path.pop()
            ns = '.'.join(path)
            match = re.match(r'^(def|theorem) ([\w.]+)', s)
            if match:
                name = ns + '.' + match[2]
                require(name not in sources, name)
                sources[name] = (m, line, match[1])
    return sources

def guide(report):
    sources = names()
    rows = {row['name']:row for row in report['rows']}
    graph = {trace['root']:trace for trace in report['traces']}
    require(set(graph)==set(rows) and set(sources)<=set(rows),'declarations')
    require(all(not row['axioms'] and row['module'] in OWN for row in rows.values()),'axiom check')
    require(report['imports']==report['trust']==0 and
            report['checked']==len(report['terms'])+report['generated'],'kernel')
    require(not (set(report['excluded']) & set(report['owners'])) and
            report['excluded']==(BASE/'forbidden.txt').read_text().splitlines(),'historical selection')
    require(report['proofs'] >= report['theorems']==sum(row['is_theorem'] for row in rows.values()),'proof counts')
    require(set(report['growth_core']) <= set(report['terms']) and
            report['support'] in report['growth_core'],'selection theorem closure')
    require(set(OWN)<=set(report['owners']) and set(rows)<=set(report['terms']),'owner coverage')
    require(not {'sorryAx','propext','Quot.sound','Classical.choice'} & set(report['terms']),'blocked terms')
    text = ['# Phase selection and growth inventory','',
        'The size counts all transitive dependencies including the declaration itself. '
        'Full statements and the dependency list for this extension are in [growth-audit.json](growth-audit.json).','',
        '| Declaration | Kind | Size |', '| --- | --- | --- |']
    for k,(m,line,kind) in sources.items():
        require(rows[k]['module']==m and rows[k]['is_theorem']==(kind=='theorem'),k)
        text.append(f"| [{'.'.join(k.split('.')[-2:])}]({m}.lean#L{line}) | {kind} | {graph[k]['size']} |")
    return '\n'.join(text)+'\n'

def check():
    ap = argparse.ArgumentParser()
    ap.add_argument('--record', action='store_true', help='save only an initial source audit in an empty output directory')
    ap.add_argument('--refresh-local', action='store_true', help='refresh the isolated local objects after verification')
    args = ap.parse_args()
    require(not (args.record and args.refresh_local),'refresh requires replay against an archive')
    require(sha(BASE/'checkpoint.json')==PARENT,'wrong contact predecessor')
    cp = BASE/'thermal/checkpoint.json'
    require(sha(cp)==SEAL,'wrong growth predecessor')
    for f,digest in load(cp)['local_files'].items():
        require(sha(BASE/f)==digest,'changed '+f)
    require(sha(HERE/'forbidden.txt')==sha(BASE/'forbidden.txt'),'exclusions')
    local = HERE/'checkpoint.json'
    if local.exists():
        for f,digest in load(local)['local_files'].items():
            require(sha(HERE/f)==digest,'changed '+f)
    if args.record:
        require(not PROOF.exists() and not REPORT.exists(), 'audit exists')
    prev = PREV/'checkpoint.json'
    require(sha(prev)=='40a4826d20b21fef907f6785bfda627309bff1110432ac242a07ea49b34cac4e','angular seal')
    cycle = CYCLE/'checkpoint.json'
    require(sha(cycle)==load(prev)['cycle_predecessor'],'product cycle seal')
    for f,digest in load(cycle)['local_files'].items():
        require(sha(CYCLE/f)==digest,'changed cycle file '+f)
    comparison = RANGE/'checkpoint.json'
    require(sha(comparison)==load(prev)['range_predecessor'],'comparison order seal')
    for f,digest in load(comparison)['local_files'].items():
        require(sha(RANGE/f)==digest,'changed comparison file '+f)
    history = HISTORY/'checkpoint.json'
    require(sha(history)==load(prev)['history_predecessor'],'retained state seal')
    for f,digest in load(history)['local_files'].items():
        require(sha(HISTORY/f)==digest,'changed history file '+f)
    thermal = THERMAL/'checkpoint.json'
    require(sha(thermal)==load(prev)['temperature_predecessor'],'temperature seal')
    for f,digest in load(thermal)['local_files'].items():
        require(sha(THERMAL/f)==digest,'changed temperature file '+f)
    earlier = EARLIER/'checkpoint.json'
    require(sha(earlier)==load(thermal)['return_predecessor'],'return seal')
    for f,digest in load(earlier)['local_files'].items():
        require(sha(EARLIER/f)==digest,'changed earlier file '+f)
    for f,digest in load(prev)['local_files'].items():
        require(sha(PREV/f)==digest,'changed angular file '+f)
    require(sha(LEAN)==load(prev)['compiler'],'compiler changed')
    require((HERE/'modules.txt').read_text().splitlines()==MODULES,'module inventory')
    subprocess.run([sys.executable,'-B','check_entrypoint.py'],cwd=BASE,check=True)
    with tempfile.TemporaryDirectory(dir=HERE, prefix='check-') as td:
        work = Path(td)
        supplied={m:sha(supplier(m)) for m in PRIOR}
        env = dict(os.environ, LEAN_PATH=str(work)+':'+str(PREV)+':'+(PREV/'lean_path.txt').read_text().strip(),
                   LEAN_SYSROOT=str(SYS),LEAN_NUM_THREADS='1')
        env.pop('LEAN_SRC_PATH',None)
        (work/'modules.txt').write_text('\n'.join(OWN)+'\n')
        shutil.copyfile(BASE/'forbidden.txt', work/'forbidden.txt')
        for m in MODULES + ['GrowthReplay']:
            loc = Path(m.replace('.','/')+'.lean')
            src = HERE/loc
            source = src.read_text()
            (work/loc).write_text(source)
            print(m,flush=True)
            cmd = [str(LEAN),'-DwarningAsError=true','-R',str(work)]
            expect = {SYS/'lib/lean/Init.olean'}
            for imp in re.findall(r'^import (\S+)',source,re.M):
                if imp=='Lean' and m=='GrowthReplay':
                    expect.add(SYS/'lib/lean/Lean.olean')
                elif imp in PRIOR:
                    expect.add(supplier(imp))
                else:
                    require(imp in PRIOR+OWN,imp)
                    expect.add(work/(imp.replace('.','/')+'.olean'))
            deps = subprocess.check_output(cmd+['--deps',str(loc)],cwd=work,env=env,text=True)
            require({Path(p) for p in deps.splitlines()}==expect,'unexpected imports '+m)
            result = subprocess.run(cmd+[str(loc),'-o',str(loc.with_suffix('.olean'))],
                                    cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = result.stdout
            require(result.returncode==0 and not any(t in log for t in ['depends on axioms','error:','PANIC','warning:']),log[:3000])
            if m=='GrowthReplay':
                print(log,flush=True)
            elif m in OWN:
                require(log.count('does not depend on any axioms')==sum(v[0]==m for v in names().values()),m)
            require(sha(work/loc)==sha(src),'changed '+m)
        require(supplied=={m:sha(supplier(m)) for m in PRIOR},'suppliers changed')
        audit = load(work/REPORT.name)
        inventory = guide(audit)
        if args.record:
            shutil.copyfile(work/REPORT.name, REPORT)
            shutil.copyfile(work/PROOF.name, PROOF)
            (HERE/'Declarations.md').write_text(inventory)
        else:
            require(sha(REPORT)==sha(work/REPORT.name) and sha(PROOF)==sha(work/PROOF.name),'different kernel output')
            require(inventory==(HERE/'Declarations.md').read_text(),'changed inventory')
            if args.refresh_local:
                for m in MODULES:
                    shutil.copyfile(work/(m+'.olean'), HERE/(m+'.olean'))
    print('Verified phase selection and growth on a clean build',flush=True)
    if not args.record:
        subprocess.run([sys.executable,'-B','replay.py'],cwd=HERE,check=True)

if __name__=='__main__':
    check()
