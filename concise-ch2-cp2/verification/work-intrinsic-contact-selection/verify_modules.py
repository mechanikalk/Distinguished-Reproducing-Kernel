"""Build each new module in topological order in a temporary output directory.
For developer workspaces containing the compiled upstream and previous-stage modules.
The combined replay ignores local compiled artifacts.
"""
from pathlib import Path
import re,json,sys,os,subprocess,tempfile,hashlib
root=Path(__file__).resolve().parent
text=(root/'replay_contact.py').read_text()
modules=re.search(r"^fresh='([^']+)'\.split",text,re.M)[1].split()
lean=Path(re.search(r'^L=(.*)$',(root/'lean.sh').read_text(),re.M)[1])
cmd=[str(lean/'bin/lean'),'-DwarningAsError=true','-s','131072','-R',str(root)]
report={}
with tempfile.TemporaryDirectory(prefix='.separate-',dir=root) as cache:
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    env.update(LEAN_SYSROOT=str(lean),LEAN_NUM_THREADS='1',
               LEAN_PATH=cache+':'+str(root)+':'+(root/'lean_path.txt').read_text().strip())
    def run(args,stdin=None):
        p=subprocess.run(cmd+args,cwd=root,env=env,text=True,input=stdin,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        if p.returncode:
            print(p.stdout[-3600:],flush=True)
            p.check_returncode()
        return p.stdout
    for m in modules:
        f=root/(m+'.lean')
        src=f.read_text()
        for i in re.findall(r'^import (\S+)',src,re.M):
            if i in modules and i not in report: raise ValueError('missing prerequisite '+i)
        out=run(['-o',str(Path(cache)/(m+'.olean')),f.name])
        roots=re.findall(r'^(?:def|theorem) (contact_\w+)',src,re.M)
        checked=re.findall(r"'([^']+)' does not depend on any axioms",out)
        if 'depends on axioms:' in out or sorted(roots)!=sorted(n.rsplit('.',1)[-1] for n in checked):
            raise ValueError('declarations in '+m)
        report[m]=dict(sha256=hashlib.sha256(f.read_bytes()).hexdigest(),names=sorted(checked))
        print(m,len(roots),flush=True)
    final=run(['--stdin'],'import '+modules[-1]+'\n#eval IO.println "Import OK"\n')
    if final.strip()!='Import OK': raise ValueError(final)
    print('Final module imported',flush=True)
path=root/'contact-modules.json'
if '--save' in sys.argv: path.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
elif json.loads(path.read_text())!=report: raise ValueError('saved module checks differ')
