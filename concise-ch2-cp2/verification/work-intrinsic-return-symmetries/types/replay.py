from pathlib import Path
import argparse,io,hashlib,json,os,re,subprocess,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
PIN='4bb423bccec10799d8a000b109d1c56571870f46de50fe7712c6eb70ecfd9f85'
def require(b,s):
    if not b: raise ValueError(s)
def sha(b): return hashlib.sha256(b).hexdigest()
def history():
    b=(ROOT/'ReturnNext.zip').read_bytes()
    require(sha(b)==PIN,'parent archive')
    for module,child in [('return-continuation','ReturnSym'),('return-symmetric','ReturnNorm'),('return-normalization','ReturnGeo'),('return-geometry','ReturnRigid'),('return-rigidity','ReturnBasis'),('return-basis','DualChart'),('dual-chart',None)]:
        prefix='work-intrinsic-'+module+'/'
        with zipfile.ZipFile(io.BytesIO(b)) as f:
            if module=='return-continuation':
                old=json.loads(f.read(prefix+'next-history.json'))['classes']
            if child is None:
                return old,f.read(prefix+'types/types-input.txt').decode(),json.loads(f.read(prefix+'types/types-audit.json'))
            b=f.read(prefix+child+'.zip')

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

def assemble():
    old,src,a=history()
    groups=a['selection']['classification']
    require(sorted(groups)==sorted(n for n,c in old.items() if c=='open_types') and len(groups)==2271,'type inventory')
    chosen=[n for n,k in groups.items() if k==['Quot.sound','propext']]
    require(len(chosen)==24,'choice-free frontier')
    chosen=[n for n in chosen if n.split(".")[-1] not in {"traceSupported_complete","traceSupported_derivation","recognized_legacy","complete_with_legacy_inputs","supported_iff"}]
    src=re.sub(r'  let scan ← scanTargets.*','',src)
    src=re.sub(r'  let targets := \("Concise.Affine.*','  let targets := ("'+' '.join(chosen)+'".splitOn " ").toArray.map String.toName',src)
    repairs=(HERE/'Repairs.lean').read_text()
    src=src.replace('open Lean Elab Command in\nrun_cmd do', repairs+'\nopen Lean Elab Command in\nrun_cmd do')
    fixes={old:'Concise.Front.Scope.'+new for new,old in re.findall(r'^theorem (\w+) : oldType% (\S+)',repairs,re.M)}
    src=re.sub(r'  let addedFixes : List .*','  let addedFixes : List (Name × Name) := #['+', '.join('(`'+a+', `'+b+')' for a,b in fixes.items())+'].toList',src)
    r=src.index('  -- The unaffected inductive packages')
    src=src[:r]+'  return ({},known,#[],raw)\n\n'+src[src.index('/-- Instantiate every new proof binder',r):]
    src=src[:src.index('  let verified ← checkKernel extra checked')]+'''  let mut records := #[]
  for n in targets do
    let some (.thmInfo old) := env.checked.get.find? n | throwError "Missing original {n}"
    let some (.thmInfo fresh) := historical.checked.get.find? n | throwError "Missing replay {n}"
    unless old.type == fresh.type && old.levelParams == fresh.levelParams do throwError "Type changed at {n}"
    let (_,q) := ((CollectAxioms.collect n).run historical).run {}
    let (_,a) := ((CollectAxioms.collect n).run env).run {}
    let bad := Declaration.thmDecl {fresh with name := `Bad ++ n, value := mkSort .zero}
    match historical.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError "Invalid proof accepted"
    | .error _ => pure ()
    let ty ← liftTermElabM do return (← Meta.ppExpr old.type).pretty 110
    records := records.push (toJson #[toJson n.toString, toJson ty, named a.axioms.toList, named q.axioms.toList])
  let mut axs := #[]
  for (n,c) in historical.constants.toList do
    if c.isAxiom then axs := axs.push n
  unless historical.header.moduleNames.isEmpty && historical.header.trustLevel == 0 do throwError "Configuration"
  IO.println ("DIRECT " ++ (Json.mkObj [
    ("trust",toJson historical.header.trustLevel.toNat), ("axioms",named axs.toList),
    ("imports",toJson historical.header.moduleNames.size),
    ("size",toJson historical.constants.toList.length),
    ("theorems",toJson (historical.constants.toList.filter (fun (_,c) => kindOf c == "theorem")).length),
    ("targets",toJson records)
  ]).compress)
'''
    return src,chosen

def evidence(src,chosen,report):
    require([n for n,t,b,a in report['targets']]==chosen and len(chosen)==19,'scope')
    require(report['trust']==0 and report['imports']==0,'kernel configuration')
    require(report['axioms']==['propext','Quot.sound'],'kernel axioms')
    require(all(a==report['axioms'] and t and set(b)<=set(a+['Classical.choice']) for _,t,b,a in report['targets']),'axiom lists')
    report.update(archive=PIN,input_sha256=sha(src.encode()),newly_proved=[],
                  repairs_sha256=sha((HERE/'Repairs.lean').read_bytes()))
    return report

def main():
    parser=argparse.ArgumentParser()
    options=parser.add_mutually_exclusive_group()
    options.add_argument('--replay',action='store_true',help='run Lean and compare to the saved report')
    options.add_argument('--save',action='store_true',help='run Lean and save the report')
    args=parser.parse_args()
    src,names=assemble()
    path=HERE/'types-audit.json'
    if args.save or args.replay:
        log=run(src).strip()
        require(log.startswith('DIRECT '),'kernel log')
        d=evidence(src,names,json.loads(log[7:]))
        if args.save:
            path.write_text(json.dumps(d,indent=1,sort_keys=True,ensure_ascii=False)+'\n')
    else:
        d=evidence(src,names,json.loads(path.read_text()))
    require(d==json.loads(path.read_text()),'saved report mismatch')
    changed=sum('Classical.choice' in b for _,_,b,_ in d['targets'])
    print(f"{len(names)} exact statements, {changed} choice reductions, {d['size']} declarations and {d['theorems']} theorems. No unconditional credit.")

if __name__=='__main__':
    main()
