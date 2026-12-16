"""Reconstruct the checked input from the pinned previous archive and this supplement."""
from pathlib import Path
import argparse, io, hashlib, json, os, re, subprocess, zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PIN = '19565b975d9195ab2ce9ae99a62f3d635fe0d6487d356bdab92edd1e597b5569'
NS = 'Concise.Front.Recovery.'
def require(ok, reason):
    if not ok:
        raise ValueError(reason)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def history():
    b=(ROOT/'ReturnBasis.zip').read_bytes()
    require(sha(b)==PIN, 'parent')
    chain=[('return-basis','DualChart'),('dual-chart','RadialGrowth'),('radial-growth','IntrinsicRows'),
      ('row-recovery','SymmetryCore'),('symmetry-core','SymmetryTrack'),('symmetry-track','BinaryReturn'),
      ('binary-return','RelationalSymmetry'),('relational-symmetry','ObservedReturn'),('observed-return',None)]
    for name,child in chain:
        prefix='work-intrinsic-'+name+'/'
        with zipfile.ZipFile(io.BytesIO(b)) as f:
            if name=='return-basis':
                exact=f.read(prefix+'exact/exact-input.txt').decode()
                old=json.loads(f.read(prefix+'basis-history.json'))['classes']
            if child is None:
                return exact,old,f.read(prefix+'search/search-input.txt').decode()
            b=f.read(prefix+child+'.zip')

def assemble():
    exact, old, search = history()
    code=(HERE/'Joint.lean').read_text()
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b',code),'source')
    names=[NS+n for n in re.findall(r'^(?:def|theorem) (\w+)',code,re.M)]
    # Supply the original arithmetic fragment and constructive double-negation proofs.
    arithmetic=exact[:exact.index('private def candidateForm')]
    checker=search[search.index('/-! Fresh proofs'):search.index('/-- Forcing all bounded')]+ '\nend Concise.ConstructiveScope\n'
    text=arithmetic.replace('\nopen Lean\n','\n')+checker+code
    targets={n:'Concise.Front.'+m for m,n in re.findall(r'^def (\w+) : Prop := oldType% (Concise\.\S+)$',arithmetic,re.M)
        if m in ('functionRule','divisionRule') or m.endswith('Conclusion')}
    targets.update({n:NS+m for m,n in re.findall(r'^def (\w+) : Prop := oldType% (Concise\.\S+)$',code,re.M)})
    require(len(targets)==13 and all(n in old for n in targets),'targets')
    text+='\nopen Lean\n'+exact[exact.index('private def named'):exact.index('namespace Concise.Front\nnamespace Lifted')]
    text+='\nopen Lean Elab Command in\nrun_cmd do\n  let env ← getEnv\n'
    text+='  let roots := ("'+' '.join(names)+'".splitOn " ").toArray.map String.toName\n'
    text+='  let supported : Array Name := #[]\n'
    text+=exact[exact.index('  let fixes : List (Name × Name)'):exact.index('  let specialized : List')]
    text+='  let boundaries : List (Name × Name) := #['+', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in targets.items())+'].toList\n'
    text+=exact[exact.index('  let mut pending := supported'):exact.index('  let targets := ("Concise.Affine')]
    text+=exact[exact.index('  let mut table := #[]',exact.index('run_cmd do')):exact.index('  let mut applications : Array Json')]
    text+=exact[exact.index('  for (n,m) in boundaries do'):exact.index('  for n in supported do',exact.index('  for (n,m) in boundaries do'))]
    text+="""
  for n in roots do
    let some (.thmInfo t) := checked.checked.get.find? n | continue
    let bad := Declaration.thmDecl {t with name := ⟪Fail ++ n, value := mkSort .zero}
    match checked.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError "Corrupted proof accepted {n}"
    | .error _ => IO.println s!"Corrupted proof rejected {n}"
  let mut scopes := #[]
  for n in [⟪Concise.Front.Recovery.search,⟪Concise.Front.Recovery.reflect,⟪Concise.Front.Recovery.geometry,⟪Concise.Front.Recovery.update,⟪Concise.Front.Recovery.reduction] do
    let mut deps : NameSet := {}
    let mut visit := #[n]
    let mut idx := 0
    while idx < visit.size do
      let m := visit[idx]!
      idx := idx + 1
      if deps.contains m then continue
      let some c := checked.checked.get.find? m | throwError "Dependency {m}"
      deps := deps.insert m
      visit := visit ++ c.getUsedConstantsAsSet.toList.toArray
      if let .inductInfo i := c then visit := visit ++ i.all.toArray ++ i.ctors.toArray
    scopes := scopes.push (toJson #[toJson n.toString,named deps.toList])
  let result := Json.mkObj [("scopes", Json.arr scopes),("table", Json.arr table), ("roots", Json.arr summary),
    ("boundaries", toJson boundaries.length), ("checked", toJson checked.constants.toList.length),
    ("trust", toJson checked.header.trustLevel.toNat), ("imports", toJson checked.header.moduleNames.size)]
  IO.println ("LEGACY " ++ result.compress)
""".replace('⟪',chr(96))
    text+=exact[exact.index('  let allProofs := (input.toList.filter'):]
    return text, names, {n:[m,old[n]] for n,m in targets.items()}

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
        print(ret.stdout[:3100])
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
