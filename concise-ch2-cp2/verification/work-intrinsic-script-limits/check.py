"""Check the sealed predecessor, build only these modules, then replay at trust zero."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PREV = HERE.parent/'work-intrinsic-modulus'
SEAL = '8e0663d4b63e3f933021b8c6c0173376bc35509f4ae356f27906c31c8f6cd8ce'
SYS = Path(os.environ.get('CONTACT_LEAN_ROOT','/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')).resolve()
LEAN = SYS/'bin/lean'
MODS = (HERE/'modules.txt').read_text().splitlines()

def require(ok, why):
    if not ok:
        raise RuntimeError(why)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    return json.loads(path.read_text())

def pinned():
    cp = PREV/'checkpoint.json'
    require(sha(cp)==SEAL, 'predecessor')
    prev = load(cp)
    require(sha(LEAN)==prev['compiler'], 'compiler')
    for name,digest in prev['local_files'].items():
        require(sha(PREV/name)==digest,name)
    require(sha(PREV/'ModCases.olean')=='1096070ac4fae65fc85315fc42de2587d69ad86d34139994d2e2c7adf9198f62','ModCases object')
    require(sha(PREV/'ModReturnPair.olean')=='bdf800b5d8436f6fdc0b46ab9d5d2d943609268c8da11ef98911ea38348389a5','ModReturnPair object')
    require(sha(PREV.parent/'work-intrinsic-return-energy/BoundSearch.olean')=='e89f65993289cc6ed4e5f322dc3ece08dacb0638c969cea2d4f5f06e0c2b0eb4','BoundSearch object')
    require(sha(PREV/'forbidden.txt')==sha(HERE/'forbidden.txt'),'exclusions')
    require((HERE/'lean_path.txt').read_text().strip()==str(PREV)+':'+(PREV/'lean_path.txt').read_text().strip(),'module path')
    require(set(MODS)=={p.stem for p in HERE.glob('*.lean') if p.stem!='ScriptReplay'},'modules')
    require(len(set(MODS))==len(MODS),'duplicate module')
    cp = HERE/'checkpoint.json'
    if cp.exists():
        for name,digest in load(cp)['local_files'].items():
            require(sha(HERE/name)==digest,name)

def names():
    result = {}
    for mod in MODS:
        path = []
        for line,s in enumerate((HERE/(mod+'.lean')).read_text().splitlines(),1):
            if s.startswith('namespace '):
                path.append(s.split()[1])
            if s.startswith('end ') and path and path[-1]==s.split()[1]:
                path.pop()
            m = re.match(r'^(theorem|def) ([\w.]+)',s)
            if m:
                key = '.'.join([*path,m[2]])
                require(key not in result,key)
                result[key]=(mod,line,m[1])
    return result

def audit():
    data = load(HERE/'script-audit.json')
    payload = gzip.decompress((HERE/'script-closure.json.gz').read_bytes())
    require(hashlib.sha256(payload).hexdigest()==data.pop('closure_sha256'),'closure mismatch')
    data.update(json.loads(payload))
    rows = {r['name']:r for r in data['rows']}
    traces = {r['root']:r for r in data['traces']}
    require(len(rows)==data['declarations'] and set(rows)==set(traces),'inventory')
    require(all(r['axioms']==[] for r in rows.values()),'axioms')
    require(data['trust']==data['imports']==0 and data['checked']==len(data['terms'])+data['generated'],'kernel')
    require(data['proofs']>=data['theorems']==sum(r['is_theorem'] for r in rows.values()),'counts')
    require(set(MODS)=={r['module'] for r in rows.values()},'module coverage')
    require(data['support'] in data['native_core'] and set(data['native_core'])<=set(data['terms']),'native closure')
    require(not any('Concise.FieldModel.' in k or 'Concise.ClaudeModel.' in k for k in data['native_core']),'native field dependency')
    require(data['mixed'] in data['mixed_core'] and set(data['mixed_core'])<=set(data['terms']),'mixed closure')
    require(not any('Concise.FieldModel.' in k or 'Concise.ClaudeModel.' in k for k in data['mixed_core']),'mixed field dependency')
    require(set(rows)<=set(data['terms']) and not set(data['terms']) & {'propext','sorryAx','Classical.choice','Quot.sound'},'terms')
    require(data['excluded']==(HERE/'forbidden.txt').read_text().splitlines() and not set(data['owners']) & set(data['excluded']),'family modules')
    for name,(mod,line,kind) in names().items():
        require(rows[name]['module']==mod and rows[name]['is_theorem']==(kind=='theorem'),name)
    return data

def rebuild(work):
    env = {k:v for k,v in os.environ.items() if not k.startswith(('LEAN','LAKE','ELAN'))}
    env.update(LEAN_SYSROOT=str(SYS),LEAN_PATH=str(work)+':'+(HERE/'lean_path.txt').read_text().strip(),LEAN_NUM_THREADS='1')
    for name in ('forbidden.txt','modules.txt'):
        shutil.copyfile(HERE/name,work/name)
    ready = {'ModCases':PREV/'ModCases.olean','ModReturnPair':PREV/'ModReturnPair.olean',
             'BoundSearch':PREV.parent/'work-intrinsic-return-energy/BoundSearch.olean'}
    for m in MODS+['ScriptReplay']:
        print(m,flush=True)
        file = m+'.lean'
        shutil.copyfile(HERE/file,work/file)
        command = [str(LEAN),'-DwarningAsError=true','-R',str(work)]
        deps = {SYS/'lib/lean/Init.olean'}
        if m=='ScriptReplay':
            ready['Lean']=SYS/'lib/lean/Lean.olean'
        for dep in re.findall(r'^import (\S+)',(work/file).read_text(),re.M):
            deps.add(ready[dep])
        found = subprocess.check_output(command+['--deps',file],cwd=work,env=env,text=True)
        require(deps=={Path(p) for p in found.splitlines()},'imports '+m)
        args = [file] if m=='ScriptReplay' else [file,'-o',m+'.olean']
        result = subprocess.run(command+args,cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        lines = result.stdout.splitlines()
        log = '\n'.join(t for t in lines if not t.startswith('REPORT '))+'\n'
        require(result.returncode==0 and not any(t in log for t in ['depends on axioms','error:','PANIC','warning:']),log[:1800])
        if m=='ScriptReplay':
            reports = [json.loads(t[7:]) for t in lines if t.startswith('REPORT ')]
            require(reports==[audit()],'replay inventory differs')
            require(log==(HERE/'replay.log').read_text(),log[:1500])
            print(log,end='',flush=True)
        else:
            printed = re.findall(r"'([^']+)' does not depend on any axioms",log)
            require(sorted(printed)==sorted(n for n,p in names().items() if p[0]==m),m+' axiom checks')
            ready[m]=work/(m+'.olean')
        require(sha(work/file)==sha(HERE/file),'source changed '+m)

if __name__=='__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('--inventory-only',action='store_true')
    args = ap.parse_args()
    pinned()
    audit()
    print('Checked sources and inventory for',len(MODS),'modules and',len(names()),'named declarations',flush=True)
    if not args.inventory_only:
        with tempfile.TemporaryDirectory(dir=HERE,prefix='check-') as folder:
            rebuild(Path(folder))
        pinned()
        print('Clean module build and in-memory kernel replay agree')
