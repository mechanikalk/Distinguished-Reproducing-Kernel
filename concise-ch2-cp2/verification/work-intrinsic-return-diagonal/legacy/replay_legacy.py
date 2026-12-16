"""Reconstruct the checked input from the pinned previous archive and this supplement."""
from pathlib import Path
import argparse, io, hashlib, json, os, re, subprocess, zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PIN = '83239f12d10dfff016b586315ff3f1316425f269b219aefd4a95217c8e1a96d0'
NS = 'Concise.Front.Filter.'
def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def sha(b):
    return hashlib.sha256(b).hexdigest()


def assemble():
    b=(ROOT/'ReturnLanguage.zip').read_bytes()
    require(sha(b)==PIN,'parent')
    with zipfile.ZipFile(io.BytesIO(b)) as f:
        prefix='work-intrinsic-return-language/legacy/'
        src=f.read(prefix+'legacy-input.txt').decode()
        targets=json.loads(f.read(prefix+'legacy-audit.json'))['targets']
        classes=json.loads(f.read('work-intrinsic-return-language/language-history.json'))['classes']
    nine=sorted(n for n,k in classes.items() if k=='open_repaired')
    require(len(nine)==9,'nine repairs')
    targets.update({n:[NS+f'r{i}', 'open_repaired'] for i,n in enumerate(nine,1)})
    added=', '.join('(`'+n+', `'+targets[n][0]+')' for n in nine)+', '
    src=src.replace('let boundaries : List (Name × Name) := #[','let boundaries : List (Name × Name) := #['+added,1)
    marker='    let c ← match fixes.lookup n with'
    # As in the original repair audit, install exact expressions (including
    # generated metadata) for the nine probes before checking any proof.
    require(src.count(marker)==1,'repair entry')
    src=src.replace(marker, """    let mut saved := c
    for (old,probe) in boundaries.take 9 do
      if probe == n then
        let .defnInfo v := c | throwError "Expected probe {n}"
        let some (.thmInfo q) := env.checked.get.find? old | throwError "Expected source {old}"
        unless v.levelParams == q.levelParams && v.type == mkSort .zero do
          throwError "Probe levels {n}"
        saved := .defnInfo {v with value := q.type}
    let c := saved
    """+marker.lstrip())
    code=(HERE/'Boundary.lean').read_text()
    names=[NS+n for n in re.findall(r'^(?:def|theorem) (\w+)',code,re.M)]
    src=src.replace('end Concise.Front.Filter',code+'\nend Concise.Front.Filter',1)
    src=re.sub(r'  let roots := .*','  let roots := ("'+' '.join(names)+'".splitOn " ").toArray.map String.toName',src)
    src=re.sub(r'  for n in \[.Concise.Front.Filter.controlZero.*','  for n in ['+', '.join(chr(96)+NS+n for n in SCOPES)+'] do',src)
    return src,names,targets

SCOPES=['vectorFrom','negativeFrom','nineExact','vectorLabel','consMeaning','shortExact','finiteCover','finiteForm','failedForm','finitePair','uniformSplit','splitExact','slotPair','slotRepeat','slotFalse','slotNil','slotAtoms','slotNatural','combinedExact']
def run(src):
    verification=ROOT.parent
    base=verification.parent
    up=verification/'work-intrinsic-script-limits'
    lean=Path('/Users/socrates/.elan/manual-toolchains/lean-4.29.1-direct')
    for path,d in json.loads((verification/'concise-audit.json').read_bytes())['source_sha256'].items():
        require(sha((base/path).read_bytes())==d,'prior source '+path)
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

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    text, names, targets=assemble()
    out=run(text).splitlines()
    logs=[l for l in out if not l.startswith('LEGACY ') and l.strip()]
    print('\n'.join(logs))
    docs=[json.loads(l[7:]) for l in out if l.startswith('LEGACY ')]
    require(len(docs)==1,'single replay')
    doc=docs[0]
    doc.update(input_sha256=sha(text.encode()),targets=targets,archive=PIN,newly_proved=[])
    require([n for n,k,t,a in doc['roots'] if not a]==names,'axiom lists')
    for f,b in [('legacy-input.txt',text),('legacy-audit.json',json.dumps(doc,indent=1,sort_keys=True,ensure_ascii=False)+'\n'),
                ('legacy-replay.log','\n'.join(logs)+'\n')]:
        if args.save:
            (HERE/f).write_text(b)
        require((HERE/f).read_text()==b,'recheck '+f)

if __name__=='__main__':
    main()
