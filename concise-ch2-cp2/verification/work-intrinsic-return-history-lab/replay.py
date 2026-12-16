from pathlib import Path
import argparse, hashlib, json, os, re, subprocess
HERE=Path(__file__).resolve().parent
VERIFY=HERE.parent
PRIOR=HERE/'prior'
def req(cond,msg):
    if not cond: raise ValueError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()

def source():
    src=(PRIOR/'legacy-input.txt').read_bytes()
    req(sha(src)=='af560a4596b9cb7d1d2cc1ff59c9c05985472a34947aba6e44b7efb6a0278a56','Prior source')
    src=src.decode()
    common=(HERE/'ReturnFiniteRules.lean').read_text()
    bridge=(HERE/'Boundary.lean').read_text()
    roots=[]
    theorems=[]
    for prefix,code in [('Concise.FiniteRules.',common),('Concise.Front.Filter.',bridge)]:
        for kind,name in re.findall(r'^(theorem|def) (\w+)',code,re.M):
            roots.append(prefix+name)
            if kind=='theorem':theorems.append(prefix+name)
    common=re.sub('^#print .*$','',common.removeprefix('import Init'),flags=re.M)
    src=src.replace('end Concise.Front.Filter',bridge+'\nend Concise.Front.Filter',1)
    src=src.replace('namespace Concise.NativeIncidenceDiagram',common+'\nnamespace Concise.NativeIncidenceDiagram',1)
    src=re.sub(r'  let roots := .*','  let roots := ("'+' '.join(roots)+'".splitOn " ").toArray.map String.toName',src)
    src=re.sub(r'  for n in \[.Concise.Front.Filter.detectDNE.*','  for n in ['+', '.join(chr(96)+n for n in theorems)+'] do',src)
    return src,roots,theorems

def run(src):
    base=VERIFY.parent
    up=VERIFY/'work-intrinsic-script-limits'
    lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
    for path,d in json.loads((VERIFY/'concise-audit.json').read_bytes())['source_sha256'].items():
        req(sha((base/path).read_bytes())==d,'prior source '+path)
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    libs=[base/'.lake/build/lib/lean']+[d/'.lake/build/lib/lean' for d in sorted((base/'.lake/packages').iterdir())
           if (d/'.lake/build/lib/lean').is_dir()]
    paths=[str(p) for p in libs]+[str(up),(up/'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(lean),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(paths))
    ret=subprocess.run([str(lean/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],
                       input=src,cwd=HERE,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode:
        print(ret.stdout[:6500])
    ret.check_returncode()
    return ret.stdout

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--save',action='store_true')
    args=ap.parse_args()
    src,names,theorems=source()
    out=run(src).splitlines()
    logs=[l for l in out if not l.startswith('LEGACY ') and l.strip()]
    print('\n'.join(logs))
    docs=[json.loads(l[7:]) for l in out if l.startswith('LEGACY ')]
    req(len(docs)==1,'single replay')
    doc=docs[0]
    doc.update(input_sha256=sha(src.encode()),newly_proved=[])
    req([n for n,k,t,a in doc['roots'] if not a]==names,'axiom lists')
    for f,val in [('legacy-audit.json',json.dumps(doc,indent=1,sort_keys=True,ensure_ascii=False)+'\n'),
                  ('legacy-replay.log','\n'.join(logs)+'\n')]:
        if args.save: (HERE/f).write_text(val)
        req((HERE/f).read_text()==val,'Saved evidence drift '+f)

