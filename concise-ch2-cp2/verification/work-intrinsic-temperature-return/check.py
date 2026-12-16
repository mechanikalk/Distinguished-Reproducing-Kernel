"""Rebuild the temperature bounds over a sealed compact return extension."""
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
PREV = HERE.parent/'work-intrinsic-return-energy'
sys.path.insert(0, str(BASE))
from build import LEAN, SYS, load, save, sha, require

PARENT = 'd214899d363614d041e46665bf6f1ad437cae1289abf17bc40b1d28ada336fcf'
PRIOR = ['ReleaseReturn','ReleaseModel','ReleaseConcrete']
MODULES = ["TempBall","TempSpread","TempDiagonal","TempRational","TempWeights","TempEscape","TempFront","TempCooling","TempShell","TempApex","TempFreeze","TempRigid","TempTailOrder","TempExponents","TempThreshold","TempScale","TempActual","TempReturn","TempModel"]
OWN = MODULES
SEAL = '7fb2393e028e1d0d2f6b5ebd06bda077ddb5288c6ec96d9163e212bf7b3a02c4'
REPORT = HERE/'temperature-audit.json'
PROOF = HERE/'Temperature.proof.gz'

def names():
    sources = {}
    for m in MODULES:
        for line, s in enumerate((HERE/(m+'.lean')).read_text().splitlines(),1):
            if s.startswith('namespace '):
                ns = s.split()[1]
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
    require(set(report['thermal_core']) <= set(report['terms']) and
            report['support'] in report['thermal_core'],'temperature closure')
    require(set(OWN)<=set(report['owners']) and set(rows)<=set(report['terms']),'owner coverage')
    require(not {'sorryAx','propext','Quot.sound','Classical.choice'} & set(report['terms']),'blocked terms')
    text = ['# Temperature and growth inventory','',
        'The size counts all transitive dependencies including the declaration itself. '
        'Full statements and the dependency list for this extension are in [temperature-audit.json](temperature-audit.json).','',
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
    require(sha(prev)=='53a6301ee1b0fc61c54f24f422c0b5d2317772774d7d13e6f00f87508af16b55','return seal')
    for f,digest in load(prev)['local_files'].items():
        require(sha(PREV/f)==digest,'changed return file '+f)
    require(sha(LEAN)==load(prev)['compiler'],'compiler changed')
    require((HERE/'modules.txt').read_text().splitlines()==MODULES,'module inventory')
    subprocess.run([sys.executable,'-B','check_entrypoint.py'],cwd=BASE,check=True)
    with tempfile.TemporaryDirectory(dir=HERE, prefix='check-') as td:
        work = Path(td)
        supplied={m:sha(PREV/(m+'.olean')) for m in PRIOR}
        env = dict(os.environ, LEAN_PATH=str(work)+':'+str(PREV)+':'+(PREV/'lean_path.txt').read_text().strip(),
                   LEAN_SYSROOT=str(SYS),LEAN_NUM_THREADS='1')
        env.pop('LEAN_SRC_PATH',None)
        (work/'modules.txt').write_text('\n'.join(OWN)+'\n')
        shutil.copyfile(BASE/'forbidden.txt', work/'forbidden.txt')
        for m in MODULES + ['TemperatureReplay']:
            loc = Path(m.replace('.','/')+'.lean')
            src = HERE/loc
            source = src.read_text()
            (work/loc).write_text(source)
            print(m,flush=True)
            cmd = [str(LEAN),'-DwarningAsError=true','-R',str(work)]
            expect = {SYS/'lib/lean/Init.olean'}
            for imp in re.findall(r'^import (\S+)',source,re.M):
                if imp=='Lean' and m=='TemperatureReplay':
                    expect.add(SYS/'lib/lean/Lean.olean')
                elif imp in PRIOR:
                    expect.add(PREV/(imp+'.olean'))
                else:
                    require(imp in PRIOR+OWN,imp)
                    expect.add(work/(imp.replace('.','/')+'.olean'))
            deps = subprocess.check_output(cmd+['--deps',str(loc)],cwd=work,env=env,text=True)
            require({Path(p) for p in deps.splitlines()}==expect,'unexpected imports '+m)
            result = subprocess.run(cmd+[str(loc),'-o',str(loc.with_suffix('.olean'))],
                                    cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = result.stdout
            require(result.returncode==0 and not any(t in log for t in ['depends on axioms','error:','PANIC','warning:']),log[:3000])
            if m=='TemperatureReplay':
                print(log,flush=True)
            elif m in OWN:
                require(log.count('does not depend on any axioms')==sum(v[0]==m for v in names().values()),m)
            require(sha(work/loc)==sha(src),'changed '+m)
        require(supplied=={m:sha(PREV/(m+'.olean')) for m in PRIOR},'suppliers changed')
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
    print('Verified temperature and growth on a clean build',flush=True)
    if not args.record:
        subprocess.run([sys.executable,'-B','replay.py'],cwd=HERE,check=True)

if __name__=='__main__':
    check()
