"""Rebuild the growth and scale extension from its pinned contact predecessor."""
from pathlib import Path
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
sys.path.insert(0, str(BASE))
from build import LEAN, SYS, load, save, sha, require

PARENT = 'd214899d363614d041e46665bf6f1ad437cae1289abf17bc40b1d28ada336fcf'
MODULES = ['ReturnBound','ReturnStages','ReturnLimit','ReturnDiagonal','ThermalUnit','ReturnBudget','ReturnFinite','ReturnCeiling']
OWN = ['thermal.' + m for m in MODULES]
REPORT = HERE/'growth-audit.json'
PROOF = HERE/'Growth.proof.gz'

def names():
    sources = {}
    for m in MODULES:
        for line, s in enumerate((HERE/(m+'.lean')).read_text().splitlines(),1):
            if s.startswith('namespace '):
                ns = s.split()[1]
            match = re.match(r'^(def|theorem) (\w+)', s)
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
    require(set(OWN)<=set(report['owners']) and set(rows)<=set(report['terms']),'owner coverage')
    require(not {'sorryAx','propext','Quot.sound','Classical.choice'} & set(report['terms']),'blocked terms')
    text = ['# Expansion and energy inventory','',
        'The size counts all transitive dependencies including the declaration itself. '
        'Full statements and the dependency list for this extension are in [growth-audit.json](growth-audit.json).','',
        '| Declaration | Kind | Size |', '| --- | --- | --- |']
    for k,(m,line,kind) in sources.items():
        require(rows[k]['module']=='thermal.'+m and rows[k]['is_theorem']==(kind=='theorem'),k)
        text.append(f"| [{'.'.join(k.split('.')[-2:])}]({m}.lean#L{line}) | {kind} | {graph[k]['size']} |")
    return '\n'.join(text)+'\n'

def check():
    ap = argparse.ArgumentParser()
    ap.add_argument('--record', action='store_true', help='save only an initial audit')
    args = ap.parse_args()
    require(sha(BASE/'checkpoint.json')==PARENT,'wrong contact predecessor')
    if args.record:
        require(not PROOF.exists() and not REPORT.exists(), 'audit exists')
    subprocess.run([sys.executable,'-B','check_entrypoint.py'],cwd=BASE,check=True)
    with tempfile.TemporaryDirectory(dir=HERE, prefix='check-') as td:
        work = Path(td)
        (work/'thermal').mkdir()
        env = dict(os.environ, LEAN_PATH=str(work)+':'+str(BASE)+':'+(BASE/'lean_path.txt').read_text().strip(),
                   LEAN_SYSROOT=str(SYS),LEAN_NUM_THREADS='1')
        env.pop('LEAN_SRC_PATH',None)
        (work/'modules.txt').write_text('\n'.join(OWN)+'\n')
        shutil.copyfile(BASE/'forbidden.txt', work/'forbidden.txt')
        for m in MODULES + ['GrowthReplay']:
            loc = Path('thermal')/(m+'.lean')
            source = (BASE/loc).read_text()
            (work/loc).write_text(source)
            print(m,flush=True)
            cmd = [str(LEAN),'-DwarningAsError=true','-R',str(work)]
            expect = {SYS/'lib/lean/Init.olean'}
            for imp in re.findall(r'^import (\S+)',source,re.M):
                if imp=='Lean' and m=='GrowthReplay':
                    expect.add(SYS/'lib/lean/Lean.olean')
                elif imp=='ContactRecoveryEntry':
                    expect.add(BASE/'ContactRecoveryEntry.olean')
                else:
                    require(imp in OWN,imp)
                    expect.add(work/(imp.replace('.','/')+'.olean'))
            deps = subprocess.check_output(cmd+['--deps',str(loc)],cwd=work,env=env,text=True)
            require({Path(p) for p in deps.splitlines()}==expect,'unexpected imports '+m)
            result = subprocess.run(cmd+[str(loc),'-o',str(loc.with_suffix('.olean'))],
                                    cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            log = result.stdout
            require(result.returncode==0 and not any(t in log for t in ['depends on axioms','error:','PANIC','warning:']),log[:3000])
            if m=='GrowthReplay':
                print(log,flush=True)
            else:
                require(log.count('does not depend on any axioms')==sum(v[0]==m for v in names().values()),m)
            require(sha(work/loc)==sha(BASE/loc),'changed '+m)
        audit = load(work/REPORT.name)
        inventory = guide(audit)
        if args.record:
            shutil.copyfile(work/REPORT.name, REPORT)
            shutil.copyfile(work/PROOF.name, PROOF)
            (HERE/'Declarations.md').write_text(inventory)
        else:
            require(sha(REPORT)==sha(work/REPORT.name) and sha(PROOF)==sha(work/PROOF.name),'different kernel output')
            require(inventory==(HERE/'Declarations.md').read_text(),'changed inventory')
    print('Verified growth and scale on a clean build',flush=True)
    if not args.record:
        subprocess.run([sys.executable,'-B','replay.py'],cwd=HERE,check=True)

if __name__=='__main__':
    check()
