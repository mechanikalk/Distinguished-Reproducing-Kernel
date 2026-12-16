from archive import *
import argparse

PARENT=('Foundation.lean','Sequence.lean','Arithmetic.lean','Products.lean','Sums.lean','Order.lean','Units.lean','Signed.lean','Fraction.lean','Rules.lean','Compare.lean','OrderRules.lean','Instances.lean','Constants.lean','Historical.lean','Cubic.lean','Boundary.lean','Continuity.lean','Consequences.lean')
PARENT+=('Extensionality.lean','Decrease.lean','Decoding.lean','Cauchy.lean','RealRead.lean','Homomorphisms.lean','Observation.lean','SectionLaws.lean','ThreeRules.lean',)
PARENT+=('Semilinear.lean','Ordered.lean','Enumeration.lean','Internal.lean','UnitGroup.lean','Stable.lean','OrderTests.lean','Simultaneous.lean','Permutations.lean','Four.lean')
PARENT+=tuple('support/'+n for n in ('Vanishing.lean','Bounds.lean','Order.lean','Membership.lean','BooleanEquality.lean','DoubleNegation.lean','Completion.lean','Residue.lean'))
SPECIAL={
 'NativeGeometrySemantics.evalTerm_update_of_not_occurs':'unmentioned',
 'NativeUniquePairSemantics.eval_assign_of_free':'pairFree',
 'NativeFiniteSumSemantics.evalSum_congr':'rowsAgree',
 'NativeIdealSemantics.eqHolds_nil':'equationsEmpty',
 'NativeIdealSemantics.eqHolds_cons':'equationsCons',
 'NativeIdealSemantics.eqHolds_append':'equationsAppend',
}
SPECIAL.update({'NativeFiniteSumSemantics.eval_instantiate':'instantiateFree',
    'NativeUniquePairSemantics.eval_substitute':'replacePair',
    'NativeFiniteSumSemantics.evalSum.eq_2':'rowStep',
    'NativeIdealSemantics.EqHolds.eq_1':'arbitraryEquations'})
SPECIAL.update({'NativeGeometrySemantics.evalTerm.eq_'+str(i):n
                for i,n in enumerate(('termNeg','termAdd','termMul','termInv','termConj'),4)})
SPECIAL.update({'NativeGeometrySemantics.evalFormula.eq_'+str(i):n
                for i,n in enumerate(('formulaEq','formulaNe','formulaAnd','formulaImp','formulaAll'),1)})
FILES=('Computation.lean','Evaluators.lean','Substitution.lean','RawInverse.lean')
NS='Concise.Front.'

def plan(p,d,r):
    text='\n'.join([p['scripts'][n] for n in PARENT]+[(HERE/n).read_text() for n in FILES])
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b',text),'source')
    roots=[NS+n for n in re.findall(r'^(?:theorem|def|abbrev) (\w+) ',text,re.M)]
    fixes={old:NS+cur for cur,old in re.findall(r'^theorem (\w+) : oldType% ([^ ]+)',text,re.M)}
    boundaries={old:NS+cur for cur,old in re.findall(r'^def (\w+) : Prop := oldType% (\S+)$',text,re.M)}
    fixes.update({old:NS+cur for cur,old in re.findall(r'^theorem (\w+) : hiddenType% "([^"]+)"',text,re.M)})
    boundaries.update({old:NS+cur for cur,old in re.findall(r'^def (\w+) : Prop := hiddenType% "([^"]+)"',text,re.M)})
    converted={old:NS+cur for cur,old in re.findall(r'^theorem (\w+) : rightSide% (\S+)',text,re.M)}
    converted.update({'Concise.CubicCertificate.formula_supported':NS+'acceptsCubic',
      'Concise.FoundationBoundary.diagonal_outside_supported_fragment':NS+'rejectsDiagonal'})
    dirty=set().union(*(set(q.keys()) for q in backpaths(d,set(fixes),AX).values()))
    a=p['reach']
    scope=a['frontier_proofs']
    allrefs=set.union(*(set(xs) for xs in scope.values()))
    common=set(a['common_cauchy_proofs'])
    helper=sorted(allrefs-dirty)
    extra=[n for n,(k,ds,axs) in d.items() if axs and n not in dirty and
           (n.startswith(('Rat.','CauSeq.')) or n in ('Field','IsCauSeq','Semifield','LinearOrder.toLattice'))
           and not n.endswith('.congr_simp') and '.eq_' not in n]
    supported=sorted(set(helper+extra)|set(fixes))
    require(not set(fixes)&dirty,'dirty type')
    blocked={n:sorted(set(xs)&dirty) for n,xs in scope.items()}
    require(all(bool(xs)==bool(set(r[n])&dirty) for n,xs in blocked.items()),'candidate mismatch')
    grouped=defaultdict(list)
    for n,xs in sorted(blocked.items()):
        b=set(xs)
        pair='Quotient.map₂._proof_1' in b
        unary='Quot.map._proof_1' in b
        if n in fixes:
            require(not b,'unproved type of '+n)
            key='proved'
        elif pair or unary:
            key='both' if pair and unary else 'binary' if pair else 'unary'
        elif 'Multiset.Nodup._proof_1' in b: key='multiset'
        elif b=={'EquivLike.toFunLike._proof_1'}: key='matrix'
        elif not b: key='residual'
        else: raise ValueError(n)
        grouped[key].append(n)
    last=p['supply']['selection']
    new_support=sorted(set(supported)-set(last['supported']))
    residual_by_axiom={n:sorted(set(d[n][1])&dirty) for n in boundaries if n in d and
        n in allrefs and set(d[n][1])&dirty and set(d[n][1])&dirty<=set(AX)}
    specialized={'Concise.'+k:NS+v for k,v in SPECIAL.items()}
    outstanding=sorted(n for n in r if p['ledger']['classes'][n]=='open_types')
    prohibited=sorted(set.union(*(set(r[n])&dirty for n in outstanding)))
    paths=rootpaths({n:r[n] for n in outstanding},backpaths(d,set(fixes),AX))
    classification={n:sorted(v) for n,v in paths.items()}
    eligible=sorted(n for n,v in paths.items() if len(v)==1)
    replays=[n for n in eligible if '.eq_' in n]
    additional={'Concise.AffineStabilizerMoment.sign_ofReal':NS+'Lifted.atReal',
        'Concise.ProjectionCoefficientSemantics.scalar_reductions_of_formula':NS+'Lifted.recoverReductions',
        'Concise.FrameCompletionExtension.auxiliaryFrame_standard':NS+'Lifted.standard',
        'Concise.KernelFromCore.complexInterpretation._proof_8':NS+'Lifted.distribute',
        'Concise.ProjectorCertificateSemantics.factor_of_formula':NS+'Lifted.factor',
        'Concise.ProductSolution.numerator_factorization':NS+'Lifted.numerator',
        'Concise.ProductSolution.denominator_factorization':NS+'Lifted.denominator',
        'Concise.NativeFiniteSumSemantics.allParameters_self':NS+'Lifted.parameters',
        'Concise.NativeFrameKernelMeaning.allParameters_self':NS+'Lifted.frameParameters',
        'Concise.NativeKernelReturnProblemMeaning.allParameters_self':NS+'Lifted.returnParameters',
        'Concise.TrianglePhase.affineTail_lift':NS+'Lifted.tail',
        'Concise.DiagonalPackets.phaseDomain_iff_entries':NS+'Lifted.phase',
        'Concise.AffineStabilizerMoment.affineLift_nonzero':NS+'Lifted.nonzeroMoment',
        'Concise.ProjectiveArithmetic.numberPoint_ne_zero':NS+'Lifted.nonzeroPoint',
        'Concise.ProjectiveInterpretation.ofComplex._proof_1':NS+'Lifted.nonzeroChart',
        'Concise.SignedMetricReadout.affineLift_nonzero':NS+'Lifted.nonzeroMetric',
        'Concise.AffineStabilizerMoment.sign_ne_zero':NS+'Lifted.sign'}
    replays=sorted(replays+list(additional))
    return dict(classification=classification,eligible=eligible,replays=replays,additional=additional,outstanding=outstanding,prohibited=prohibited,specialized=specialized,converted=converted,new_support=new_support,residual_by_axiom=residual_by_axiom,groups=dict(grouped),roots=roots,fixes=fixes,helper=helper,common=sorted(common-dirty),supported=supported,
                boundaries=boundaries,blocked=blocked,common_remaining=sorted(common&dirty),
                body=re.sub(r'^import .*\n','',text,flags=re.M))

def source(p,s):
    prior=p['test']
    body=p['replay'].split('private def LegacyCapture.')[0]+s['body']
    body+='\nset_option maxRecDepth 16000\nset_option maxHeartbeats 0\nopen Lean\n'
    body+='''
private def candidateForm (mode : String) (t : Expr) : Option Expr := do
  match t with
  | .forallE n a b c => return .forallE n a (← candidateForm mode b) c
  | .app (.app op a) b =>
    if mode == "negative" then
      if t.isAppOf `Ne && t.getAppArgs[0]! == mkConst `Bool then
        return mkApp2 op (mkConst `Bool.false) (mkConst `Bool.true)
      else none
    else if t.isAppOf `Eq || t.isAppOf `Iff then
      let x := if mode == "right" then b else a
      return mkApp2 op x x
    else none
  | _ => none

private def scanTargets (source : Lean.Environment) (targets dirty : List String) :
    IO (Array Json) := do
  let blocked := Std.HashSet.ofList dirty
  let mut rows := #[]
  for n in targets do
    let some (.thmInfo old) := source.checked.get.find? n.toName
      | throw (IO.userError s!"Unknown old target {n}")
    let mut outcome := "outside"
    for mode in ["right","left","negative"] do
      let some t := candidateForm mode old.type | continue
      if t.getUsedConstants.any (fun k => blocked.contains k.toString) then continue
      outcome := "different"
      if Kernel.isDefEqGuarded source {} old.type t then
        outcome := mode
        break
    rows := rows.push (toJson #[n, outcome])
  return rows

noncomputable def ExactComparison.input : Concise.Front.Interpretation :=
  ⟨fun x => -x,fun x y => x+y,fun x y => x*y,fun x => x⁻¹,fun x => star x⟩

'''
    body+=prior[prior.index('private def named'):prior.index('  let supported := (')]
    body+="""
  let scan ← scanTargets env ("OLDTARGETS".splitOn " ") ("BLOCKEDREFS".splitOn " ")
  let roots := ("NEW".splitOn " ").toArray.map String.toName
  let supported := ("HELPERS".splitOn " ").toArray.map String.toName
  let fixes : List (Name × Name) := #[FIXES].toList
  let specialized : List (Name × Name) := #[SPECIALIZE].toList
  let converted : List (Name × Name) := #[REDUCTIONS].toList
  let boundaries : List (Name × Name) := #[BOUNDARIES].toList
"""
    body=body.replace('OLDTARGETS',' '.join(s['outstanding'])).replace('BLOCKEDREFS',' '.join(s['prohibited']))
    body=body.replace('NEW',' '.join(s['roots'])).replace('HELPERS',' '.join(s['supported']))
    body=body.replace('BOUNDARIES',', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in s['boundaries'].items()))
    body=body.replace('SPECIALIZE',', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in s['specialized'].items()))
    body=body.replace('REDUCTIONS',', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in s['converted'].items()))
    body=body.replace('FIXES',', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in s['fixes'].items()))
    for n in (*s['fixes'], *s['boundaries']):
        if n.startswith('_private.'):
            body=body.replace('('+chr(96)+n+', ', '("'+n+'".toName, ')
        if n.startswith('Real.definition._proof_1._@.'):
            real='Name.mkNum (Name.mkStr (Name.mkStr (Name.mkNum '+chr(96)+'Real.definition._proof_1.«_@».Mathlib.Data.Real.Basic 1175651576) "_hygCtx") "_hyg") 8'
            body=body.replace('('+chr(96)+n+', ', '('+real+', ')
    a=prior[prior.index('  let mut pending := supported'):prior.index('  for (n,m) in supportTypes')]
    a=a.replace(' ++ fragmentNames ++ roots',' ++ roots').replace('roots ++ fragmentNames.qsort Name.lt','roots ++ supported')
    a=a.replace('    if c.isAxiom',"""
    let c ← match fixes.lookup n with
      | none => pure c
      | some m => do
        let .thmInfo orig := c | throwError "Original theorem {n}"
        let some (.thmInfo helper) := env.checked.get.find? m | throwError "Helper theorem {m}"
        unless orig.type == helper.type && orig.levelParams == helper.levelParams do
          throwError "Type mismatch for {n}"
        pure (.thmInfo {orig with value := mkConst m (orig.levelParams.map Level.param)})
    if c.isAxiom""")
    a=a.replace('    table := table.push (toJson #[n.toString, kindOf c])',"""
    let owner := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i]!.toString
      | none => "Local"
    table := table.push (toJson #[n.toString, kindOf c, owner])""")
    a=a.replace('  let mut input :','  let mut fromNode : Std.HashMap Name Name := {}\n  let mut input :')
    a=a.replace('    if c.isAxiom ||',"""
    if c.isAxiom then
      let mut trail := [n]
      let mut last := n
      for _ in [:20] do
        let some q := fromNode[last]? | break
        trail := q :: trail
        last := q
      throwError "Excluded path {trail}"
    for m in c.getUsedConstantsAsSet.toList do
      unless fromNode.contains m || input.contains m do fromNode := fromNode.insert m n
    if c.isAxiom ||""")
    body+=a
    body+="""
  let mut applications : Array Json := #[]
  if (checked.checked.get.find? `ExactComparison.input).isSome then throwError "Arithmetic imported"
  for (n,m) in specialized do
    let some (.thmInfo c) := checked.checked.get.find? m | throwError "Missing universal lemma {m}"
    let some (.thmInfo old) := env.checked.get.find? n | throwError "Missing historical type {n}"
    if (checked.checked.get.find? n).isSome then throwError "Historical proof imported {n}"
    let .forallE _ op body _ := c.type | throwError "Expected an interpretation {m}"
    unless op.isConstOf `Concise.Front.Interpretation do throwError "Bad interpretation {m}"
    let ops := mkConst `ExactComparison.input
    let target := body.instantiate1 ops
    unless old.levelParams == c.levelParams && Kernel.isDefEqGuarded env {} old.type target do
      throwError "Specialization failure {n}"
    let replayDecl := Declaration.thmDecl {old with name := `SpecializedTest ++ n, value := mkApp c.value ops}
    match env.toKernelEnv.addDeclCore 0 replayDecl none with
    | .ok _ => applications := applications.push (toJson #[n.toString,m.toString])
    | .error _ => throwError "Rejected specialization {n}"
  let mut conversions : Array Json := #[]
  for (n,m) in converted do
    let some (.thmInfo c) := checked.checked.get.find? m | throwError "Missing computed theorem {m}"
    let some (.thmInfo old) := env.checked.get.find? n | throwError "Missing historical theorem {n}"
    unless old.levelParams == c.levelParams && old.type != c.type &&
        Kernel.isDefEqGuarded env {} old.type c.type do throwError "No conversion at {n}"
    if (checked.checked.get.find? n).isSome then throwError "Used historical proof {n}"
    let replayDecl := Declaration.thmDecl {old with name := `ComputedTest ++ n, value := c.value}
    match env.toKernelEnv.addDeclCore 0 replayDecl none with
    | .ok _ => conversions := conversions.push (toJson #[n.toString,m.toString])
    | .error _ => throwError "Raw version rejected at {n}"
    let bad := Declaration.thmDecl {old with name := `ComputedTest ++ n, value := mkSort .zero}
    match env.toKernelEnv.addDeclCore 0 bad none with
    | .ok _ => throwError "Bad version accepted at {n}"
    | .error _ => pure ()
  for (n,m) in boundaries do
    let some c := checked.checked.get.find? m | throwError "Missing target expression {m}"
    let some old := env.checked.get.find? n | throwError "Missing historical target {n}"
    let some v := c.value? true | throwError "Missing definition {m}"
    let expanded := v.replace fun e =>
      if e.isConstOf `Concise.Front.tailConclusion._proof_1 then
        (checked.checked.get.find? e.constName!).bind (·.value? true)
      else none
    unless expanded == old.type && old.levelParams == c.levelParams do
      throwError "Historical expression mismatch {m} and {n}"
    if (checked.checked.get.find? n).isSome then throwError "Used open historical proof {n}"
  for n in supported do
    let some c := checked.checked.get.find? n | throwError "Missing checked support {n}"
    let some old := env.checked.get.find? n | throwError "Missing historical support {n}"
    unless old.type == c.type && old.levelParams == c.levelParams do throwError "Changed type {n}"
    match fixes.lookup n with
    | some m =>
      unless c.value? true == some (mkConst m (old.levelParams.map Level.param)) do throwError "Wrong proof {n}"
    | none =>
      unless old.value? true == c.value? true do throwError "Changed value {n}"
  let some (.thmInfo solv) := env.checked.get.find? `Concise.Front.equivalent
    | throwError "Missing equivalence"
  let bad := Declaration.thmDecl {solv with name := `Frontier.bad, value := mkSort .zero}
  match checked.toKernelEnv.addDeclCore 0 bad none with
  | .ok _ => throwError "Corrupted equivalence accepted"
  | .error _ => IO.println "Corrupted equivalence rejected"
  let result := Json.mkObj [("scan",Json.arr scan),("applications",Json.arr applications),("conversions",Json.arr conversions),("table", Json.arr table), ("roots", Json.arr summary),
    ("boundaries", toJson boundaries.length), ("checked", toJson checked.constants.toList.length), ("trust",toJson checked.header.trustLevel.toNat),
    ("imports",toJson checked.header.moduleNames.size)]
  IO.println ("FRONTIER " ++ result.compress)

"""
    body+=prior[prior.index('  let allProofs :='):]
    discharge=(HERE/'Additive.lean').read_text()+'\n'+(HERE/'ProductsLift.lean').read_text()+'\n'+(HERE/'Cyclic.lean').read_text()+'\n'+(HERE/'Equality.lean').read_text()+'\n'+(HERE/'Gate.lean').read_text()+'\n'+(HERE/'Joint.lean').read_text()+'\n'+(HERE/'Discharge.lean').read_text()
    check=(HERE/'Verification.lean').read_text().replace('TARGETLIST',' '.join(s['replays'])).replace('EXTRAFIX',', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in s['additional'].items()))
    body=body.replace('open Elab Command in\nrun_cmd do',discharge+'\nopen Lean Elab Command in\nrun_cmd do',1)
    body=body.replace('  let mut table := #[]',check+'\n  let mut table := #[]',1)
    body=body.replace('("scan",Json.arr scan),','("scan",Json.arr scan),("reductions",Json.arr reductions),("details",Json.arr details),("bridges",Json.arr bridges),("conversion_at",toJson convertedProofs),')
    return body.replace('if let .inductDecl .. := decl then','if true then')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    args=parser.parse_args()
    p=baseline()
    d,r=graph(p)
    s=plan(p,d,r)
    print('Support',len(s['supported']),'new',len(s['new_support']),'direct obligations',len(s['helper']),flush=True)
    text=source(p,s)
    out=run(text,p)
    a,=[json.loads(l[9:]) for l in out.splitlines() if l.startswith('FRONTIER ')]
    logs=[l for l in out.splitlines() if not l.startswith('FRONTIER ') and l.strip()]
    require('Corrupted equivalence rejected' in logs and len(logs)==4,'log')
    require(a['imports']==a['trust']==0 and all(not ax for n,k,t,ax in a['roots']),'kernel checks')
    s.pop('body')
    a.update(selection=s,newly_proved=sorted(set(s['groups']['proved'])-set(p['parent']['newly_proved'])),control_rejected=True,input_sha256=sha(text.encode()),
             archive=CHART,memberships=logs[1:],sources={f:sha((HERE/f).read_bytes()) for f in (*FILES,'archive.py','replay_exact.py','Discharge.lean','Verification.lean','Additive.lean','ProductsLift.lean','Cyclic.lean','Equality.lean','Gate.lean','Joint.lean')})
    print('\n'.join(logs),flush=True)
    for f,content in [('exact-input.txt',text),('exact-audit.json',dump(a)),('exact-replay.log','\n'.join(logs)+'\n')]:
        if args.save: (HERE/f).write_text(content)
        else: require((HERE/f).read_text()==content,f)
