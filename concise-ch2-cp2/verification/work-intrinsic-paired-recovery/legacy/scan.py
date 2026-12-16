"""Read the original compiled Concise library without invoking Lake or writing to its source tree."""
import json,subprocess,os,hashlib,zipfile
from pathlib import Path
H=Path(__file__).parent.resolve()
R=H.parent
P=R.parent/'work-intrinsic-script-limits'
MAIN=R.parent.parent
L=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
SCOPE='e339cf17d4962d01871efb4bb5de6a8e69e135e87b2678f10dc77e0e5b5130a0'
JOINT='a9d0a7882258bf6f629c3e771e80e4b779ba1af2c56c7d47db42572f69beb374'

def require(test, message):
    if not test:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def roots_for_replay():
    candidates=json.loads((R/'candidates.json').read_text())
    roots={n:r for n,r in candidates['residual'].items() if not r['axioms'] and r['report']==0}
    require(len(roots)==320 and sha(json.dumps(roots,sort_keys=True,ensure_ascii=False).encode())==SCOPE,
            'legacy historical selection')
    archive=R/'JointAdjoints.zip'
    require(sha(archive.read_bytes())==JOINT,'basis archive')
    with zipfile.ZipFile(archive) as z:
        basis=json.loads(z.read('work-intrinsic-joint-adjoints/joint-basis.json'))
    for n,r in roots.items():
        old=basis['entries'][n]
        require(old['report']==0 and not old['axioms'] and r['statement']==old['statement'],n)
    return roots

def run(code):
    env=os.environ.copy()
    env.pop('LEAN_SRC_PATH',None)
    libs=[MAIN/'.lake/build/lib/lean']
    libs+=[d/'.lake/build/lib/lean' for d in sorted((MAIN/'.lake/packages').iterdir()) if (d/'.lake/build/lib/lean').is_dir()]
    paths=[str(p) for p in libs]+[str(P),(P/'lean_path.txt').read_text().strip()]
    env.update(LEAN_SYSROOT=str(L),LEAN_NUM_THREADS='1',LEAN_PATH=':'.join(paths))
    ret=subprocess.run([str(L/'bin/lean'),'-s','131072','-DwarningAsError=true','--stdin'],input=code,cwd=P,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if ret.returncode:
        print('\n'.join(l for l in ret.stdout.splitlines() if 'error' in l)[:1280],flush=True)
        print(ret.stdout[-980:],flush=True)
    ret.check_returncode()
    return ret.stdout

def signatures(roots):
    pins=json.loads((H/'legacy-pins.json').read_text())
    for path,digest in pins.items():
        require(sha((H/path).read_bytes())==digest,'wrong dependency '+path)
    original=json.loads((R.parent/'concise-audit.json').read_bytes())
    for path,digest in original['source_sha256'].items():
        require(sha((MAIN/path).read_bytes())==digest,'changed prior source '+path)
    s='import Concise\n\nset_option format.width 120\nset_option pp.universes true\n\n'+''.join('#check @'+n+'\n' for n in sorted(roots))
    raw=run(s)
    checks={}
    for line in raw.splitlines():
        if line.startswith(('Concise.','@Concise.')):
            name=line.split()[0].lstrip('@').split('.{')[0]
            require(name not in checks,'duplicate old signature '+name)
            checks[name]=[line]
        elif line.startswith(' '):
            checks[name].append(line)
        elif line.strip(): raise ValueError('unexpected line '+line[:180])
    require(checks.keys()==roots.keys(),'missing signatures')
    signatures={n:'\n'.join(v).strip() for n,v in checks.items()}
    for n,value in signatures.items():
        require(value==roots[n]['statement'].strip(),'signature drift '+n)
    print('Reproduced',len(signatures),'original signatures exactly.',flush=True)
    return dict(original=roots, reproduced=signatures, signature_input_sha256=sha(s.encode()),
                scope_sha256=SCOPE, joint_sha256=JOINT, pins=pins)
