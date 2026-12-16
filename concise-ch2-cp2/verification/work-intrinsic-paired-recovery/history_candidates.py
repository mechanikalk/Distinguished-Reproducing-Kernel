"""Historical selection preflight. Use --save to write candidates.json.
The independent replay tests all selected roots in the empty kernel.
"""
from pathlib import Path
from collections import Counter
import hashlib,json,re,subprocess,zipfile,argparse

ROOT = Path(__file__).resolve().parent
PREV = ROOT.parent/'work-intrinsic-script-limits'
SIGNED = '701ebbd63b6b45cf12a2908cbb7da25b12b7fd2aeba99410395d249e5cf1b041'
JOINT = 'a9d0a7882258bf6f629c3e771e80e4b779ba1af2c56c7d47db42572f69beb374'
EXTRA = 'GrowthExamples Concise.IncidenceNegSubCore Concise.IncidenceReciprocalCore Concise.NativeExpansionCore Concise.NativeFiniteSumCodecs Concise.NativeFrameKernelCore Concise.NativeKernelReturnProblemCore Concise.NativeQuadranceCore Concise.OptionLeafCore Concise.PowerCertificateCore Concise.ProjectionCoefficientCore Concise.ProjectorCertificateCore'.split()
PURE = set('CompactCubicCore CubicCheckerCore IncidenceCertificateCore IncidenceNegSubCore IncidenceReciprocalCore NativeAdjointKernelCore NativeCompanionCore NativeEqualityCodecs NativeEqualityCore NativeEqualityProblemCore NativeExpansionCore NativeFiniteSumCodecs NativeFiniteSumCore NativeFrameKernelCore NativeGeometryCodecs NativeGeometryCore NativeIdealCore NativeKernelReturnCore NativeKernelReturnProblemCore NativeQuadranceCore NativeUniquePairCodecs NativeUniquePairCore OptionLeafCore PolynomialSemanticsCore PowerCertificateCore ProductCertificateCore ProjectionCoefficientCore ProjectorCertificateCore'.split())

def sha(data):
    return hashlib.sha256(data).hexdigest()

def require(test,msg):
    if not test:
        raise ValueError(msg)

def archived():
    joint,signed = ROOT/'JointAdjoints.zip',ROOT/'SignedDiagonal.zip'
    require(sha(joint.read_bytes())==JOINT and sha(signed.read_bytes())==SIGNED,'archive hashes')
    with zipfile.ZipFile(joint) as z:
        basis=json.loads(z.read('work-intrinsic-joint-adjoints/joint-basis.json'))
        imports=set(json.loads(z.read('work-intrinsic-joint-adjoints/joint-imports.json'))['modules'])
    with zipfile.ZipFile(signed) as z:
        read=lambda f:z.read('work-intrinsic-signed-diagonal/'+f)
        require(sha(read('JointAdjoints.zip'))==JOINT,'older archive')
        require(read('forbidden.txt')==(ROOT/'forbidden.txt').read_bytes(),'exclusions')
        prior=json.loads(read('signed-closure.json'))
        require(prior['audit_sha256']==sha(read('signed-audit.json')),'prior replay')
    records={n:r for n,r in basis['entries'].items() if r['report'] is not None}
    known=set(records)&prior['terms'].keys()
    require(len(records)==7343 and len(known)==2364,'prior historical inventory')
    for n in known:
        require(not records[n]['axioms'] and prior['terms'][n][1]=='theorem' and
                records[n]['statement'].strip()==prior['terms'][n][2].strip(),'earlier type '+n)
    wanted={n:r for n,r in records.items() if n not in known and not r['axioms']}
    require(len(wanted)==2261 and all(re.fullmatch(r"[\w.']+",n) for n in wanted),'candidate set')
    return basis['reports'],records,known,wanted,imports

# Include equation names explicitly so that Lean materializes lazy theorems.
# The auxiliary aliases are excluded from the proof dependency set.
def commands(wanted):
    first=sorted(n for n,r in wanted.items() if r['report']==0 and n.split('.')[1] in PURE)
    lazy=[n for n in first if re.search(r'\.(eq_(?:\d+|def)|congr_simp)$',n)]
    directives=[f'private def CaptureEarlier.eq{i} := @{n}' for i,n in enumerate(lazy)]
    return first,directives

def scan(wanted,first,directives):
    code='\n'.join(['import '+m for m in EXTRA+['TurnAdjoint','GrowthModel','Lean']]+[
        'set_option maxRecDepth 16000','set_option maxHeartbeats 0',*directives,
        'set_option format.width 120','set_option pp.universes true',
        *('#check @'+n for n in first),'set_option pp.universes false',
        'set_option format.width 110','open Lean Elab Command'])
    code+=r"""
run_cmd do
  let env ← getEnv
  let wanted := ("WANTED".splitOn " ").map String.toName
  let blocked := (← IO.FS.lines "forbidden.txt").map String.toName
  let owner (n : Name) :=
    ((env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i]!)).getD `GeneratedEquations
  let excludes (m : Name) : Bool :=
    [`thermal.ReturnBudget, `thermal.ThermalUnit].contains m || m.toString.startsWith "Energy" ||
    blocked.contains m
  for m in env.header.moduleNames do
    if m.toString.startsWith "Mathlib" || m.toString.startsWith "Drk" ||
        m.toString.startsWith "Energy" then throwError "Bad import {m}"
    IO.println s!"MOD {m}"
  let mut closure : CollectAxioms.State := {}
  for n in wanted do
    let some c := env.find? n | continue
    let .thmInfo _ := c | throwError "Expected theorem {n}"
    let m := owner n
    if excludes m then
      IO.println ("OMIT " ++ (toJson #[n.toString,m.toString]).compress)
      continue
    let ty ← liftTermElabM do
      withOptions (fun opt => opt.setBool `pp.proofs true) do
        return (← Meta.ppExpr c.type).pretty 110
    IO.println ("ROOT " ++ (toJson #[n.toString,m.toString,ty]).compress)
    let (_, next) := ((CollectAxioms.collect n).run env).run closure
    unless next.axioms.isEmpty do throwError "Axioms in {n}: {next.axioms}"
    closure := next
  for n in closure.visited.toList do
    let some c := env.checked.get.find? n | throwError "Missing {n}"
    let m := owner n
    if excludes m || c.isUnsafe || c.isPartial || c.isAxiom ||
        n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk" ||
        n.toString.contains "CaptureEarlier" then throwError "Bad dependency {n} in {m}"
    if let .quotInfo _ := c then throwError "Quotient primitive {n}"
    if m == `GeneratedEquations then IO.println s!"GEN {n}"
""".replace('WANTED',' '.join(sorted(wanted)))
    ret=subprocess.run(['sh','lean.sh','-s','131072','--stdin'],input=code,text=True,cwd=PREV,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ret.returncode:
        print('\n'.join(s for s in ret.stdout.splitlines() if 'error' in s)[:1600])
        raise RuntimeError(ret.stdout[-800:])
    checks,roots,blocked,mods,gen={},{},{},set(),set()
    for line in ret.stdout.splitlines():
        if line.startswith('MOD '):
            mods.add(line[4:])
        elif line.startswith('ROOT '):
            n,mod,ty=json.loads(line[5:])
            require(n in wanted and n not in roots,'unexpected theorem '+n)
            roots[n]=(mod,ty)
        elif line.startswith('GEN '):
            gen.add(line[4:])
        elif line.startswith('OMIT '):
            n,mod=json.loads(line[5:])
            blocked[n]=mod
        elif line.startswith(('Concise.','@Concise.')):
            name=line.split()[0].lstrip('@').split('.{')[0]
            require(name not in checks,'duplicate signature '+name)
            checks[name]=[line]
        elif line.startswith(' '):
            checks[name].append(line)
        elif line.strip():
            raise ValueError('unexpected output '+line)
    require(set(first)==checks.keys(),'signature inventory')
    return roots,blocked,mods,gen,{n:'\n'.join(cs).strip() for n,cs in checks.items()}

def build():
    reports,records,known,wanted,prior_imports=archived()
    first,directives=commands(wanted)
    roots,blocked,mods,gen,printed=scan(wanted,first,directives)
    require(len(roots)==1905 and len(gen)==195 and len(blocked)==14,'live counts')
    require(set(EXTRA)<=mods and prior_imports<=mods,'imports')
    require({n.split('.')[1] for n in mods if n.startswith('Concise.')}==PURE,'native imports')
    require(all(n.startswith(('Concise.','_private._stdin.0.Concise.')) for n in gen),'generated names')
    selected,residual={},{}
    for n,r in sorted(records.items()):
        if n in known:
            continue
        hist=dict(statement=r['statement'],report=r['report'])
        if n in roots:
            mod,ty=roots[n]
            row=dict(hist,module=mod,type=ty)
            if n in printed:
                row['checked_signature']=printed[n]
                row['match']='signature' if printed[n]==r['statement'].strip() else 'name_only'
            else:
                require(ty.strip()==r['statement'].strip(),'type discrepancy '+n)
                row['match']='type'
            selected[n]=row
        else:
            reason=('historical_axioms' if r['axioms'] else 'excluded_owner' if n in blocked
                    else 'outside_imports')
            residual[n]=dict(hist,reason=reason,module=blocked.get(n),axioms=r['axioms'])
    matches=dict(Counter(d['match'] for d in selected.values()))
    reasons=dict(Counter(d['reason'] for d in residual.values()))
    require(len(records)==len(known)+len(selected)+len(residual),'partition')
    return dict(baseline_sha256=SIGNED,joint_sha256=JOINT,reports=reports,
                extra=EXTRA,imports=sorted(mods),added_imports=sorted(mods-prior_imports),
                directives=directives,generated=sorted(gen),previous=sorted(known),
                selected=selected,residual=residual,matches=matches,reasons=reasons)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    result=build()
    dest=ROOT/'candidates.json'
    if args.save:
        dest.write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
    else:
        require(json.loads(dest.read_text())==result,'saved selection differs')
    print(len(result['selected']),'eligible theorem roots,',len(result['generated']),'generated dependencies')
    print(result['matches'], result['reasons'])
