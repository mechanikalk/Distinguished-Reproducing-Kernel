from pathlib import Path
import argparse,io,hashlib,json,os,re,subprocess,zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
PIN='b317f1244aec5b53fc21b80e4cb91a5b7f0840d5f71f172a63ae4c5827e95e1e'
PREVIOUS='83239f12d10dfff016b586315ff3f1316425f269b219aefd4a95217c8e1a96d0'
SIGNATURES=['Concise.ConstructiveCompleteness.traceSupported_derivation',
    'Concise.ConstructiveCompleteness.traceSupported_complete',
    'Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs',
    'Concise.ConstructiveScope.complete','Concise.ConstructiveScope.derivation']
BRIDGES=['Concise.Front.Scope.'+n for n in ['legacyCheck','directCheck','nonnull','exactFive','selector','records']]

def contactNames():
    c=(HERE/"Contact.lean").read_text()+(HERE/"Polynomial.lean").read_text()+(HERE/"Residual.lean").read_text()+(HERE/"Focus.lean").read_text()+(HERE/"Language.lean").read_text()
    return ["Concise.Front.Scope."+name for name in re.findall(r'^(?:theorem|def|inductive) (\w+)',c,re.M)]

def calibrationNames():
    c=(HERE/"Calibration.lean").read_text()+(HERE/"Specialization.lean").read_text()
    return ["Concise.Front.Calibration."+name for name in re.findall(r'^(?:theorem|abbrev|def) (\w+)',c,re.M)]

def require(b,s):
    if not b: raise ValueError(s)
def sha(b): return hashlib.sha256(b).hexdigest()
def parent():
    b=(ROOT/'ReturnDiagonal.zip').read_bytes()
    require(sha(b)==PIN,'parent archive')
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        for f in ['Contact.lean','Bridge.lean','Repairs.lean','Polynomial.lean','Residual.lean','Focus.lean','Language.lean','Survey.lean']:
            require((HERE/f).read_bytes()==z.read('work-intrinsic-return-diagonal/types/'+f),'prior '+f)
        b=z.read('work-intrinsic-return-diagonal/ReturnLanguage.zip')
    require(sha(b)==PREVIOUS,'language archive')
    with zipfile.ZipFile(io.BytesIO(b)) as z:
        for f in ['Contact.lean','Bridge.lean','Repairs.lean','Polynomial.lean','Residual.lean','Focus.lean','Language.lean']:
            require((HERE/f).read_bytes()==z.read('work-intrinsic-return-language/types/'+f),'prior '+f)
        b=z.read('work-intrinsic-return-language/ReturnFocus.zip')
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

def history(graph=False):
    b=parent()
    for module,child in [('return-intermediate','ReturnOrbit'),('return-symmetries','ReturnNext'),('return-continuation','ReturnSym'),('return-symmetric','ReturnNorm'),('return-normalization','ReturnGeo'),('return-geometry','ReturnRigid'),('return-rigidity','ReturnBasis'),('return-basis','DualChart'),('dual-chart',None)]:
        prefix='work-intrinsic-'+module+'/'
        with zipfile.ZipFile(io.BytesIO(b)) as f:
            if module=='return-intermediate':
                old=json.loads(f.read(prefix+'mid-history.json'))['classes']
            if module=='return-normalization':
                search=f.read(prefix+'legacy/legacy-input.txt').decode()
            if child is None:
                if graph:
                    b=f.read(prefix+'RadialGrowth.zip')
                    for folder,member in [('radial-growth','IntrinsicRows.zip'),('row-recovery','SymmetryCore.zip'),
                            ('symmetry-core','SymmetryTrack.zip'),('symmetry-track','BinaryReturn.zip'),
                            ('binary-return','RelationalSymmetry.zip'),('relational-symmetry','ObservedReturn.zip'),
                            ('observed-return','StateExtension.zip'),('state-extension','GrowthClosure.zip'),
                            ('growth-closure','PairExpansion.zip'),('pair-expansion','types/types-graph.gz')]:
                        with zipfile.ZipFile(io.BytesIO(b)) as z:
                            b=z.read('work-intrinsic-'+folder+'/'+member)
                    return old,b
                return old,search,f.read(prefix+'types/types-input.txt').decode(),json.loads(f.read(prefix+'types/types-audit.json'))
            b=f.read(prefix+child+'.zip')

MARKERS=['Classical.choice','Quot.sound','propext','Quot.map._proof_1',
         'Quotient.map₂._proof_1','EquivLike.toFunLike._proof_1','Multiset.Nodup._proof_1']

def verifySurvey(report):
    # Independent historical graph in the archive. Discard all proof-body
    # edges before deriving the reach sets or checking shortest paths.
    from collections import defaultdict, Counter
    import gzip
    old,historyGraph=history(graph=True)
    data={}
    roots={}
    for line in gzip.decompress(historyGraph).decode().splitlines():
        if line.startswith('EDGE '):
            n,k,deps,_=json.loads(line[5:])
            data[n]={m for m,ty in deps if k!='theorem' or ty}
        elif line.startswith('ROOT '):
            n,deps=json.loads(line[5:])
            if old.get(n)=='open_types': roots[n]=set(deps)
    require(len(data)==45393 and len(roots)==2271,'archived graph')
    data.update(roots)
    rev=defaultdict(list)
    active=set(roots)
    work=list(roots)
    for n in work:
        for m in data[n]:
            rev[m].append(n)
            if m not in active:
                active.add(m)
                work.append(m)
    dist={}
    for m in MARKERS:
        d={m:0}
        q=[m]
        for n in q:
            for adj in rev[n]:
                if adj not in d:
                    d[adj]=d[n]+1
                    q.append(adj)
        dist[m]=d
    survey=report['survey']
    require([row[0] for row in survey['roots']]==sorted(roots),'survey coverage')
    counts=Counter()
    byEq=Counter()
    outcomes=Counter()
    for n,markers,path,outcome in survey['roots']:
        require(markers==[m for m in MARKERS if n in dist[m]],'signature markers '+n)
        if markers:
            require(path[-1]==markers[0] and len(path)==dist[path[-1]][n],'distance '+n)
            require(all(y in data[x] for x,y in zip([n]+path,path)),'dependency path '+n)
        else:
            require(not path,'spurious path '+n)
        m=markers[0] if markers else 'none'
        counts[m]+=1
        if n.endswith('.eq_1'): byEq[m]+=1
        outcomes[(outcome,n.endswith('.eq_1'))]+=1
    # These four helper types already cover every marked signature.
    # Each has singleton witnesses even if the three axioms are also allowed.
    sets=[found for _,found,_,_ in survey['roots']]
    helpers=MARKERS[3:]
    require(sum(bool(set(found) & set(helpers)) for found in sets)==2263,'four-helper coverage')
    require([sets.count([m]) for m in helpers]==[7,8,2,16],'irredundant helpers')
    require([sum(m in row for row in sets) for m in MARKERS]==[1939,510,0,2229,2230,1954,1356],
            'dependency totals')
    require([counts[m] for m in MARKERS+['none']]==[1939,9,0,289,8,2,16,8],'barrier partition')
    require([byEq[m] for m in MARKERS+['none']]==[174,1,0,32,2,2,0,0],'equation partition')
    require(len(work)==survey['nodes']==11270 and survey['edges']==175742 and
            sum(len(data[n]) for n in work)==175129,'signature graph')
    require(outcomes=={('other',False):2059,('reflexive',True):211,('nonreflexive',False):1},
            'kernel reflection tests')
    require([n for n,_,_,result in survey['roots'] if result=='nonreflexive']==
            ['Concise.TrianglePhase.affineTail_lift'],'tail test')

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
    src=src.replace('open Lean Elab Command in\nrun_cmd do', (HERE/'Survey.lean').read_text()+clean+repairs+(HERE/'Bridge.lean').read_text()+(HERE/'Contact.lean').read_text()+(HERE/'Polynomial.lean').read_text()+(HERE/'Residual.lean').read_text()+(HERE/'Focus.lean').read_text()+(HERE/'Language.lean').read_text()+(HERE/'Calibration.lean').read_text()+(HERE/'Specialization.lean').read_text()+'\nopen Lean Elab Command in\nrun_cmd do')
    fixes={old:'Concise.Front.Scope.'+new for new,old in re.findall(r'^theorem (\w+) : oldType% (\S+)',repairs,re.M)}
    src=re.sub(r'  let addedFixes : List .*','  let addedFixes : List (Name × Name) := #['+', '.join('(`'+a+', `'+b+')' for a,b in fixes.items())+'].toList',src)
    src=src.replace('  let mut pending := supported ++ roots ++ #[',
        '  let contacts := ("'+' '.join(contactNames())+'".splitOn " ").toArray.map String.toName\n  let calibration := ("'+' '.join(calibrationNames())+'".splitOn " ").toArray.map String.toName\n  let mut pending := calibration ++ contacts ++ supported ++ roots ++ #[')
    roots=BRIDGES
    src=src.replace('  let addedFixes :', '  let more := ("'+' '.join(roots)+'".splitOn " ").toArray.map String.toName\n  let addedFixes :')
    src=src.replace('pullRules env checked targets addedFixes','pullRules env checked (targets ++ more) addedFixes')
    r=src.index('  -- The unaffected inductive packages')
    src=src[:r]+'  return ({},known,#[],raw)\n\n'+src[src.index('/-- Instantiate every new proof binder',r):]
    src=src[:src.index('  let verified ← checkKernel extra checked')]+'''  let surveyRoots := ("'''+ ' '.join(sorted(groups)) +'''".splitOn " ").toArray.map String.toName
  let observation ← survey env surveyRoots
  let mut records := #[]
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
  let mut fragment : Std.HashMap Name ConstantInfo := {}
  let mut explore := calibration
  let mut index := 0
  while index < explore.size do
    let n := explore[index]!
    index := index + 1
    if fragment.contains n then continue
    let some c := input[n]? | throwError "Missing calibration dependency {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial then throwError "Calibration dependency {n}"
    fragment := fragment.insert n c
    explore := explore ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then explore := explore ++ v.all.toArray ++ v.ctors.toArray
  let certified ← checkKernel fragment start
  unless certified.header.moduleNames.isEmpty && certified.header.trustLevel == 0 do
    throwError "Calibration configuration"
  let mut calRows := #[]
  for n in calibration do
    let some c := env.checked.get.find? n | throwError "Missing calibration source {n}"
    let some fresh := certified.checked.get.find? n | throwError "Missing calibration proof {n}"
    unless c.type == fresh.type && c.levelParams == fresh.levelParams do throwError "Calibration type {n}"
    let (_,q) := ((CollectAxioms.collect n).run certified).run {}
    let ty ← liftTermElabM do return (← Meta.ppExpr c.type).pretty 110
    if let .thmInfo th := fresh then
      let bad := Declaration.thmDecl {th with name := `Bad ++ n, value := mkSort .zero}
      match certified.toKernelEnv.addDeclCore 0 bad none with
      | .ok _ => throwError "Corrupted calibration proof accepted"
      | .error _ => pure ()
    calRows := calRows.push (toJson #[toJson n.toString,toJson (kindOf fresh),toJson ty,named q.axioms.toList])
  let mut oldEight := #[]
  for (n,m) in [(`Concise.NativeFiniteSumSemantics.allParameters_self,`Concise.Front.parameterConclusion),
      (`Concise.NativeFrameKernelMeaning.allParameters_self,`Concise.Front.frameConclusion),
      (`Concise.NativeKernelReturnProblemMeaning.allParameters_self,`Concise.Front.returnConclusion),
      (`Concise.ProjectiveArithmetic.numberPoint_ne_zero,`Concise.Front.pointConclusion),
      (`Concise.ProjectiveInterpretation.ofComplex._proof_1,`Concise.Front.chartConclusion),
      (`Concise.AffineStabilizerMoment.affineLift_nonzero,`Concise.Front.momentConclusion),
      (`Concise.SignedMetricReadout.affineLift_nonzero,`Concise.Front.metricConclusion),
      (`Concise.TrianglePhase.affineTail_lift,`Concise.Front.tailConclusion)] do
    let some c := certified.checked.get.find? m | throwError "Missing target expression {m}"
    let some old := env.checked.get.find? n | throwError "Missing historical target {n}"
    let some v := c.value? true | throwError "Missing definition {m}"
    let expanded := v.replace fun e =>
      if e.isConstOf `Concise.Front.tailConclusion._proof_1 then
        (certified.checked.get.find? e.constName!).bind (·.value? true)
      else none
    unless expanded == old.type && old.levelParams == c.levelParams do
      throwError "Historical expression mismatch {m} and {n}"
    if (certified.checked.get.find? n).isSome then throwError "Used open historical proof {n}"
    oldEight := oldEight.push (toJson #[n.toString,m.toString])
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
    ("survey",observation), ("calibration",toJson calRows), ("eight",toJson oldEight),
    ("calibration_size",toJson certified.constants.toList.length),
    ("calibration_proofs",toJson (certified.constants.toList.filter (fun (_,c) => kindOf c == "theorem")).length),
    ("calibration_quotients",named (fragment.keys.filter (fun n => (`Quot).isPrefixOf n))),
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
    require([n for n,k,t,a in report['calibration'] if k in ('definition','theorem') and t and not a]==calibrationNames(),'calibration names and axioms')
    require(sorted(n for n,m in report['eight'])==sorted(n for n,ms,p,o in report['survey']['roots'] if not ms),'eight signature checks')
    require([report[k] for k in ['contact_alone','contact_proofs','contact_kernel','size','theorems',
            'calibration_size','calibration_proofs','calibration_quotients']]==
            [15834,10849,17700,18357,12295,1923,817,['Quot','Quot.mk']],'kernel sizes')
    require(len(report['calibration'])==42 and sum(k=='theorem' for _,k,_,_ in report['calibration'])==26,
            'calibration inventory')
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
    verifySurvey(report)
    report.update(archive=PIN,calibration_sha256=sha((HERE/'Calibration.lean').read_bytes()),specialization_sha256=sha((HERE/'Specialization.lean').read_bytes()),survey_sha256=sha((HERE/'Survey.lean').read_bytes()),language_sha256=sha((HERE/'Language.lean').read_bytes()),focus_sha256=sha((HERE/'Focus.lean').read_bytes()),residual_sha256=sha((HERE/'Residual.lean').read_bytes()),polynomial_sha256=sha((HERE/'Polynomial.lean').read_bytes()),contact_sha256=sha((HERE/'Contact.lean').read_bytes()),input_sha256=sha(src.encode()),newly_proved=[],
                  bridge_sha256=sha((HERE/'Bridge.lean').read_bytes()),repairs_sha256=sha((HERE/'Repairs.lean').read_bytes()))
    return report

def checkCore():
    s=(HERE/'Calibration.lean').read_text()
    require(not re.search(r'^import ',s,re.M),'core imports')
    names=["Concise.Front.Calibration."+n for n in re.findall(r'^(?:theorem|abbrev|def) (\w+)',s,re.M)]
    env=os.environ.copy()
    env.pop('LEAN_PATH',None)
    env.pop('LEAN_SRC_PATH',None)
    tool=env.get('LEAN','lean')
    output=subprocess.run([tool,'-DwarningAsError=true','--stdin'],env=env,
               input=s+'\n'+'\n'.join('#print axioms '+n for n in names)+'\n',cwd=HERE,
               text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    expected=[f"'{n}' does not depend on any axioms" for n in names]
    if output.returncode or output.stdout.splitlines()!=expected:
        raise ValueError(output.stdout)
    print(f"{len(names)} standalone Lean core declarations with no imported modules beyond Init and no axiom dependencies.")

def main():
    parser=argparse.ArgumentParser()
    options=parser.add_mutually_exclusive_group()
    options.add_argument('--replay',action='store_true',help='run Lean and compare to the saved report')
    options.add_argument('--save',action='store_true',help='run Lean and save the report')
    options.add_argument('--core',action='store_true',help='check the standalone module and all its axiom lists with Lean on PATH')
    args=parser.parse_args()
    if args.core: return checkCore()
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
    print("Eight historical signatures equivalent jointly to unique return. 42 calibration declarations with empty axiom lists, replayed among 1,923 declarations and 817 theorems.")
    print("Four helper types cover 2,263 of 2,271 signatures with every theorem body excluded.")
    print("211 exact eq_1 reflexivity proofs checked in the imported environment. All 211 have a signature dependency.")
    changed=sum('Classical.choice' in b for _,_,b,_ in d['targets'])
    print(f"{len(contactNames())} contact declarations without axioms. {d['contact_alone']} declarations including {d['contact_proofs']} proofs in the separate contact kernel.")
    print(f"{len(names)} exact statements, {changed} choice reductions, {d['size']} declarations and {d['theorems']} theorems. Five exact types reduced to common contacts on each of two concrete charts. No unconditional credit.")

if __name__=='__main__':
    main()
