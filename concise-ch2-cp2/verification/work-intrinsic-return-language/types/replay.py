from pathlib import Path
import argparse,io,hashlib,json,os,re,subprocess,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
PIN='0259ad82e79fc261aba8c96171f7ed46f356c0bb6cef947ba841446536039d33'
SIGNATURES=['Concise.ConstructiveCompleteness.traceSupported_derivation',
    'Concise.ConstructiveCompleteness.traceSupported_complete',
    'Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs',
    'Concise.ConstructiveScope.complete','Concise.ConstructiveScope.derivation']
BRIDGES=['Concise.Front.Scope.'+n for n in ['legacyCheck','directCheck','nonnull','exactFive','selector','records']]

def contactNames():
    c=(HERE/"Contact.lean").read_text()+(HERE/"Polynomial.lean").read_text()+(HERE/"Residual.lean").read_text()+(HERE/"Focus.lean").read_text()+(HERE/"Language.lean").read_text()
    return ["Concise.Front.Scope."+name for name in re.findall(r'^(?:theorem|def|inductive) (\w+)',c,re.M)]

def require(b,s):
    if not b: raise ValueError(s)
def sha(b): return hashlib.sha256(b).hexdigest()
def parent():
    b=(ROOT/'ReturnFocus.zip').read_bytes()
    require(sha(b)==PIN,'parent archive')
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        for f in ['Contact.lean','Bridge.lean','Repairs.lean','Polynomial.lean','Residual.lean','Focus.lean']:
            require((HERE/f).read_bytes()==z.read('work-intrinsic-return-focus/types/'+f),'prior '+f)
        b=z.read('work-intrinsic-return-focus/ReturnResidual.zip')
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        for f in ['Contact.lean','Bridge.lean','Repairs.lean','Polynomial.lean','Residual.lean']:
            require((HERE/f).read_bytes()==z.read('work-intrinsic-return-residual/types/'+f),'prior '+f)
        b=z.read('work-intrinsic-return-residual/ReturnContact.zip')
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        for f in ['Contact.lean','Bridge.lean','Repairs.lean','Polynomial.lean']:
            require((HERE/f).read_bytes()==z.read('work-intrinsic-return-contact/types/'+f),'prior '+f)
        b=z.read('work-intrinsic-return-contact/ReturnExt.zip')
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        return z.read('work-intrinsic-return-extension/ReturnMid.zip')

def history():
    b=parent()
    for module,child in [('return-intermediate','ReturnOrbit'),('return-symmetries','ReturnNext'),('return-continuation','ReturnSym'),('return-symmetric','ReturnNorm'),('return-normalization','ReturnGeo'),('return-geometry','ReturnRigid'),('return-rigidity','ReturnBasis'),('return-basis','DualChart'),('dual-chart',None)]:
        prefix='work-intrinsic-'+module+'/'
        with zipfile.ZipFile(io.BytesIO(b)) as f:
            if module=='return-intermediate':
                old=json.loads(f.read(prefix+'mid-history.json'))['classes']
            if module=='return-normalization':
                search=f.read(prefix+'legacy/legacy-input.txt').decode()
            if child is None:
                return old,search,f.read(prefix+'types/types-input.txt').decode(),json.loads(f.read(prefix+'types/types-audit.json'))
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
        print(ret.stdout[:6800])
    ret.check_returncode()
    return ret.stdout

def assemble():
    old,text,src,a=history()
    groups=a['selection']['classification']
    require(sorted(groups)==sorted(n for n,c in old.items() if c=='open_types') and len(groups)==2271,'type inventory')
    chosen=[n for n,k in groups.items() if k==['Quot.sound','propext']]
    require(len(chosen)==24,'choice-free frontier')
    remaining={n for n in chosen if n.split('.')[-1] in {'traceSupported_complete','traceSupported_derivation','complete_with_legacy_inputs'}}
    require(remaining==set(SIGNATURES[:3]),'compatibility statements')
    require(set(SIGNATURES[3:])==set(n for n,k in old.items() if k=='open_search'),'direct statements')
    chosen=[n for n in chosen if n not in remaining]
    clean=text[text.index('namespace Concise.ConstructiveScope'):text.index('/-- If the principle is extended to every Boolean stream')]
    clean=re.sub(r'^#print .*','',clean,flags=re.M)+'\nend Concise.ConstructiveScope\n'
    src=re.sub(r'  let scan ← scanTargets.*','',src)
    src=re.sub(r'  let targets := \("Concise.Affine.*','  let targets := ("'+' '.join(chosen)+'".splitOn " ").toArray.map String.toName',src)
    repairs=(HERE/'Repairs.lean').read_text()
    src=src.replace('open Lean Elab Command in\nrun_cmd do', clean+repairs+(HERE/'Bridge.lean').read_text()+(HERE/'Contact.lean').read_text()+(HERE/'Polynomial.lean').read_text()+(HERE/'Residual.lean').read_text()+(HERE/'Focus.lean').read_text()+(HERE/'Language.lean').read_text()+'\nopen Lean Elab Command in\nrun_cmd do')
    fixes={old:'Concise.Front.Scope.'+new for new,old in re.findall(r'^theorem (\w+) : oldType% (\S+)',repairs,re.M)}
    src=re.sub(r'  let addedFixes : List .*','  let addedFixes : List (Name × Name) := #['+', '.join('(`'+a+', `'+b+')' for a,b in fixes.items())+'].toList',src)
    src=src.replace('  let mut pending := supported ++ roots ++ #[',
        '  let contacts := ("'+' '.join(contactNames())+'".splitOn " ").toArray.map String.toName\n  let mut pending := contacts ++ supported ++ roots ++ #[')
    roots=BRIDGES
    src=src.replace('  let addedFixes :', '  let more := ("'+' '.join(roots)+'".splitOn " ").toArray.map String.toName\n  let addedFixes :')
    src=src.replace('pullRules env checked targets addedFixes','pullRules env checked (targets ++ more) addedFixes')
    r=src.index('  -- The unaffected inductive packages')
    src=src[:r]+'  return ({},known,#[],raw)\n\n'+src[src.index('/-- Instantiate every new proof binder',r):]
    src=src[:src.index('  let verified ← checkKernel extra checked')]+'''  let mut records := #[]
  for n in targets ++ more do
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
  let mut dedicated : Std.HashMap Name ConstantInfo := {}
  let mut work := contacts
  let mut pos := 0
  while pos < work.size do
    let n := work[pos]!
    pos := pos + 1
    if dedicated.contains n then continue
    let some c := input[n]? | throwError "Missing contact dependency {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial then throwError "Excluded contact dependency {n}"
    dedicated := dedicated.insert n c
    work := work ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then work := work ++ v.all.toArray ++ v.ctors.toArray
  let mut basis : Std.HashMap Name ConstantInfo := {}
  let mut pendingBasis := #[`Concise.Front.Scope.recurrenceLaw]
  let mut cursor := 0
  while cursor < pendingBasis.size do
    let n := pendingBasis[cursor]!
    cursor := cursor + 1
    if basis.contains n then continue
    let some c := dedicated[n]? | throwError "Missing recurrence dependency {n}"
    basis := basis.insert n c
    pendingBasis := pendingBasis ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then pendingBasis := pendingBasis ++ v.all.toArray ++ v.ctors.toArray
  let mut focusBasis : Std.HashMap Name ConstantInfo := {}
  let mut pendingLookup := #[`Concise.Front.Scope.sameFocus]
  let mut cursorFocus := 0
  while cursorFocus < pendingLookup.size do
    let n := pendingLookup[cursorFocus]!
    cursorFocus := cursorFocus + 1
    if focusBasis.contains n then continue
    let some c := dedicated[n]? | throwError "Missing agreement dependency {n}"
    focusBasis := focusBasis.insert n c
    pendingLookup := pendingLookup ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then pendingLookup := pendingLookup ++ v.all.toArray ++ v.ctors.toArray
  let mut polarBasis : Std.HashMap Name ConstantInfo := {}
  let mut pendingMeet := #[`Concise.Front.Scope.meets]
  let mut cursorMeet := 0
  while cursorMeet < pendingMeet.size do
    let n := pendingMeet[cursorMeet]!
    cursorMeet := cursorMeet + 1
    if polarBasis.contains n then continue
    let some c := dedicated[n]? | throwError "Missing polar dependency {n}"
    polarBasis := polarBasis.insert n c
    pendingMeet := pendingMeet ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then pendingMeet := pendingMeet ++ v.all.toArray ++ v.ctors.toArray
  let solo ← checkKernel dedicated start
  unless solo.header.moduleNames.isEmpty && solo.header.trustLevel == 0 do throwError "Contact configuration"
  let mut rows := #[]
  for n in contacts do
    let some old := env.checked.get.find? n | throwError "Missing {n}"
    let some fresh := solo.checked.get.find? n | throwError "Missing {n}"
    unless fresh.type == old.type && fresh.levelParams == old.levelParams do throwError "Changed {n}"
    let (_,q) := ((CollectAxioms.collect n).run solo).run {}
    let ty ← liftTermElabM do return (← Meta.ppExpr old.type).pretty 110
    if let .thmInfo th := fresh then
      let bad := Declaration.thmDecl {th with name := `Bad ++ n, value := mkSort .zero}
      match solo.toKernelEnv.addDeclCore 0 bad none with
      | .ok _ => throwError "Corrupted proof accepted"
      | .error _ => pure ()
    rows := rows.push (toJson #[toJson n.toString,toJson (kindOf fresh),toJson ty,named q.axioms.toList])
  let mut signatures := #[]
  for (a,b) in [(`Concise.ConstructiveCompleteness.traceSupported_derivation, `Concise.Front.Scope.direct),
      (`Concise.ConstructiveCompleteness.traceSupported_complete, `Concise.Front.Scope.exactOld),
      (`Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs, `Concise.Front.Scope.legacy),
      (`Concise.ConstructiveScope.complete, `Concise.ConstructiveScope.scOne_complete),
      (`Concise.ConstructiveScope.derivation, `Concise.ConstructiveScope.scOne_derivation)] do
    let some (.thmInfo th) := env.checked.get.find? a | throwError "Missing original {a}"
    let some (.defnInfo ty) := historical.checked.get.find? b | throwError "Missing proposition {b}"
    unless th.levelParams == ty.levelParams && th.type == ty.value do throwError "Changed type {a}"
    if (historical.checked.get.find? a).isSome then throwError "Original proof included {a}"
    let pp ← liftTermElabM do return (← Meta.ppExpr th.type).pretty 110
    signatures := signatures.push (toJson #[a.toString,b.toString,pp])
  let mut axs := #[]
  for (n,c) in historical.constants.toList do
    if c.isAxiom then axs := axs.push n
  unless historical.header.moduleNames.isEmpty && historical.header.trustLevel == 0 do throwError "Configuration"
  IO.println ("DIRECT " ++ (Json.mkObj [
    ("trust",toJson historical.header.trustLevel.toNat), ("axioms",named axs.toList),
    ("imports",toJson historical.header.moduleNames.size),
    ("size",toJson historical.constants.toList.length),
    ("theorems",toJson (historical.constants.toList.filter (fun (_,c) => kindOf c == "theorem")).length),
    ("contact_alone",toJson solo.constants.toList.length),
    ("contact_proofs",toJson (solo.constants.toList.filter (fun (_,c) => kindOf c == "theorem")).length),
    ("contact_quotients",named (dedicated.keys.filter (fun n => (`Quot).isPrefixOf n))),
    ("recurrence_basis",named basis.keys), ("focus_basis",named focusBasis.keys), ("polar_basis",named polarBasis.keys), ("contacts",toJson rows), ("contact_kernel",toJson checked.constants.toList.length),
    ("signature_checks",toJson signatures), ("targets",toJson records)
  ]).compress)
'''
    with zipfile.ZipFile(io.BytesIO(parent())) as z:
        checked=z.read('work-intrinsic-return-intermediate/legacy/legacy-input.txt').decode()
    fold=checked[checked.index('  let allProofs := (input.toList.filter'):]
    fold=re.sub(r'\binput\b','receiptInput',fold)
    src+="""
  let mut receiptInput : Std.HashMap Name ConstantInfo := {}
  for (n,c) in historical.constants.toList do receiptInput := receiptInput.insert n c
  let checked := historical
  let roots := targets ++ more
"""+fold
    return src,chosen

def evidence(src,chosen,report):
    if len(report['targets'])>21:
        report['bridges']=report['targets'][21:]
        report['targets']=report['targets'][:21]
    require([n for n,t,b,a in report['targets']]==chosen and len(chosen)==21,'scope')
    require([n for n,k,t,a in report['contacts'] if k in ('definition','theorem','inductive') and t and not a]==contactNames(),'contact proofs')
    require(0 < report['contact_proofs'] < report['contact_alone'] < report['contact_kernel'] < report['size'],'contact kernel')
    require(len(contactNames())==186 and sum(k=='theorem' for _,k,_,_ in report['contacts'])==140,'contact scope')
    require([report[k] for k in ['contact_alone','contact_proofs','contact_kernel','size','theorems']]==
            [15834,10849,17652,18309,12266],'environment sizes')
    require([n.split('.')[-1] for n,k,_,_ in report['contacts'] if k=='inductive']==
            ['Horner','Algebraic','Ready','Drawing','Region'],'new inductives')
    basis=report['recurrence_basis']
    require(len(set(basis))==len(basis)==61 and 'Concise.Front.Scope.recurrenceLaw' in basis,'recurrence dependencies')
    logic=set('And Eq Exists False Iff Ne Not Or Prod id And.intro Eq.refl Exists.intro Iff.intro Or.inl Or.inr Prod.fst Prod.mk Prod.snd'.split())
    allowed=set('Drawing Region axial draws isolatedMark more recurrenceLaw recurrent window'.split())
    require(all(n in logic or n.startswith(('Concise.NativeIncidencePlane.', 'Concise.NativeIncidenceDiagram.'))
                or (n.startswith('Concise.Front.Scope.') and n.split('.')[3] in allowed) for n in basis),'geometric basis')
    position=report['focus_basis']
    require(len(set(position))==len(position)==64 and 'Concise.Front.Scope.sameFocus' in position,'agreement dependencies')
    incidence='Concise.NativeIncidenceDiagram.LocalBook.Profile.'
    state=incidence+'OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.'
    additional={'Concise.Front.Scope.sameFocus','Concise.Front.Scope.focus',
        incidence+'KernelEdges',incidence+'ConstantRow'}|{state+n for n in
        ['Links','Growth.Step','Range.Precedes','Range.Fixed','Range.Hull']}
    dropped={'Concise.Front.Scope.'+n for n in ['recurrent','recurrenceLaw','draws','window']}|{
        incidence+'OrbitPlane.Polar.Adjoint',state+'SquareValue'}
    require(set(position)-set(basis)==additional and set(basis)-set(position)==dropped,'agreement basis')
    polar=report['polar_basis']
    added={'Concise.Front.Scope.'+n for n in ['polarSet','pairwiseMeet','meets']}
    removed=dropped|{'Concise.Front.Scope.isolatedMark'}
    require(len(polar)==len(set(polar))==57 and set(polar)-set(basis)==added and
            set(basis)-set(polar)==removed,'common incidence basis')
    require(not report['contact_quotients'],'contact primitive quotients')

    require(report['trust']==0 and report['imports']==0,'kernel configuration')
    require(report['axioms']==['propext','Quot.sound'],'kernel axioms')
    require(all(a==report['axioms'] and t and set(b)<=set(a+['Classical.choice']) for _,t,b,a in report['targets']),'axiom lists')
    require([n for n,t,b,a in report['bridges']]==BRIDGES,'bridge names')
    require(all(a==report['axioms'] and t for _,t,_,a in report['bridges']),'bridge axiom lists')
    require([a for a,b,t in report['signature_checks'] if b and t]==SIGNATURES,'signature coverage')
    require(sum('Classical.choice' in b for _,_,b,_ in report['targets'])==19,'choice reductions')
    report.update(archive=PIN,language_sha256=sha((HERE/'Language.lean').read_bytes()),focus_sha256=sha((HERE/'Focus.lean').read_bytes()),residual_sha256=sha((HERE/'Residual.lean').read_bytes()),polynomial_sha256=sha((HERE/'Polynomial.lean').read_bytes()),contact_sha256=sha((HERE/'Contact.lean').read_bytes()),input_sha256=sha(src.encode()),newly_proved=[],
                  bridge_sha256=sha((HERE/'Bridge.lean').read_bytes()),repairs_sha256=sha((HERE/'Repairs.lean').read_bytes()))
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
        lines=log.splitlines()
        d=evidence(src,names,json.loads(lines[0][7:]))
        d['memberships']=lines[1:]
        if args.save:
            path.write_text(json.dumps(d,indent=1,sort_keys=True,ensure_ascii=False)+'\n')
    else:
        d=evidence(src,names,json.loads(path.read_text()))
    scopes=['verified-bit','first-step and all radial fixed-state','finite-depth']
    expected=[f"Verified {d['theorems']} {k} memberships each "+
              ('on the constructed table, on the countable complex model and ' if k!='finite-depth' else '')+
              'universally under WholeComparison' for k in scopes]
    require(d['memberships']==expected,'proof recording')
    require(d==json.loads(path.read_text()),'saved report mismatch')
    changed=sum('Classical.choice' in b for _,_,b,_ in d['targets'])
    print(f"{len(contactNames())} contact declarations without axioms. {d['contact_alone']} declarations including {d['contact_proofs']} proofs in the separate contact kernel.")
    print(f"{len(names)} exact statements, {changed} choice reductions, {d['size']} declarations and {d['theorems']} theorems. Five exact types reduced to common contacts on each of two concrete charts. No unconditional credit.")

if __name__=='__main__':
    main()
