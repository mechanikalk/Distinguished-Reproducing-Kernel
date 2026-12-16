import argparse
from survey import *
NS='Concise.QuotientBoundary.'
def targets(d,r):
    return sorted(m for m in {k for n in r if n!=SOLE for k in r[n]} if not d[m][2])

def supporting_quotients(d):
    paths=backpaths(d,set(),QUOT)
    return sorted(n for n,(k,ds,ax) in d.items() if not ax and any(n in paths[t] for t in paths))

def source(p,d,r):
    support=(HERE/'Boundary.lean').read_text()
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b',support),'source')
    roots=[NS+n for n in re.findall(r'^(?:theorem|def) (\w+)',support,flags=re.M)]
    probes=re.findall(r'^def (\w+) : Prop := supportType% ([.\w]+)',support,flags=re.M)
    probes=[(NS+short,name) for short,name in probes]
    require(len(roots)==26 and len(probes)==5,'root inventory')
    template=p['replay']
    body=template[:template.index('private def LegacyCapture.')]+re.sub(r'^import .*\n','',support,flags=re.M)
    body+='\nset_option maxRecDepth 16000\nset_option maxHeartbeats 0\nopen Lean\n'
    names=sorted(n for n in r if n!=SOLE)
    body+='\n'.join('private abbrev BoundaryProbe.probe'+str(i)+' := @'+n
                     for i,n in enumerate(names) if re.search(r'\.(eq_\w+|congr_simp)$',n))+'\n'
    kernel=template[template.index('private def named'):template.index('private def source?')]
    kernel=kernel.replace('      | .thmInfo v => pure (.thmDecl v)',"""
      | .quotInfo _ =>
        if n != `Quot then continue
        deps := ({} : NameSet).insert `Eq
        pure .quotDecl
      | .thmInfo v => pure (.thmDecl v)""")
    body+=kernel
    code="""
open Elab Command in
run_cmd do
  let env ← getEnv
  let supported := ("SUPPORT".splitOn " ").toArray.map String.toName
  let names := ("TARGETS".splitOn " ").toArray.map String.toName
  let fragments := ("QUOTIENTHELPERS".splitOn " ").toArray
  let wanted := Std.HashSet.ofArray fragments
  let mut fragmentNames := #[]
  for (n,_) in env.constants.toList do
    if wanted.contains n.toString then fragmentNames := fragmentNames.push n
  unless fragmentNames.size == fragments.size do throwError "Expected all quotient helpers"
  let roots := ("FRESH".splitOn " ").toArray.map String.toName
  let supportTypes : Array (Name × Name) := #[PROBES]
  let mut pending := supported ++ fragmentNames ++ roots ++ #[RECORDS, `Eq, `Quot, `Quot.mk, `Quot.ind, `Quot.lift]
  let mut input : Std.HashMap Name ConstantInfo := {}
  let mut pendingPos := 0
  while pendingPos < pending.size do
    let n := pending[pendingPos]!
    pendingPos := pendingPos + 1
    if input.contains n then continue
    let some c := env.checked.get.find? n | throwError "Missing source {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || n == `sorryAx then throwError "Excluded {n}"
    input := input.insert n c
    pending := pending ++ c.getUsedConstantsAsSet.toList.toArray
    if let .inductInfo v := c then pending := pending ++ v.all.toArray ++ v.ctors.toArray
  let start ← mkEmptyEnvironment 0
  unless start.constants.toList.isEmpty && start.header.moduleNames.isEmpty &&
      start.header.trustLevel == 0 do throwError "Expected empty environment"
  let checked ← checkKernel input start
  unless checked.header.moduleNames.isEmpty && checked.header.trustLevel == 0 do throwError "Kernel config"
  let mut table := #[]
  for (n,c) in input.toList do
    let some z := checked.checked.get.find? n | throwError "Not replayed {n}"
    unless kindOf c == kindOf z && c.type == z.type && c.levelParams == z.levelParams &&
        c.value? true == z.value? true do throwError "Changed declaration {n}"
    table := table.push (toJson #[n.toString, kindOf c])
  for (n,c) in checked.constants.toList do
    unless input.contains n do
      unless kindOf c == "recursor" do throwError "Additional declaration {n}"
  let mut summary := #[]
  for n in roots ++ fragmentNames.qsort Name.lt do
    let (_,scan) := ((CollectAxioms.collect n).run checked).run {}
    unless scan.axioms.isEmpty do throwError "Unexpected axioms {n}"
    let some c := checked.checked.get.find? n | throwError "Missing root {n}"
    let ty ← liftTermElabM do return (← Meta.ppExpr c.type).pretty 110
    summary := summary.push (toJson #[toJson n.toString,toJson (kindOf c),toJson ty,named scan.axioms.toList])
  for (n,m) in supportTypes do
    let some (.thmInfo old) := env.checked.get.find? m | throwError "Missing support target {m}"
    let some (.defnInfo probe) := checked.checked.get.find? n | throwError "Missing support probe {n}"
    unless old.levelParams == probe.levelParams && old.type == probe.value &&
           (checked.checked.get.find? m).isNone do throwError "Support statement {n}"
  -- Each test is independent. A clean constant must be available if it is
  -- directly mentioned by any target, even when other references are blocked.
  let mut failsRefl := #[]
  for n in roots do
    unless n.toString.contains ".witness" do continue
    let some (.thmInfo witness) := checked.checked.get.find? n | throwError "Witness {n}"
    let .forallE _ _ goal _ := witness.type | throwError "Expected implication"
    let .app (.app (.app (.const `Eq us) α) lhs) _ := goal | throwError "Expected equality"
    if goal.hasLooseBVars || !witness.levelParams.isEmpty then throwError "Expected closed equality"
    let same := mkApp3 (mkConst `Eq us) α lhs lhs
    let direct := mkApp2 (mkConst `Eq.refl us) α lhs
    let test := fun ty => Declaration.thmDecl {
      witness with name := `BoundaryProbe.refl, type := ty, value := direct }
    match checked.toKernelEnv.addDeclCore 0 (test same) none with
    | .error _ => throwError "Reflexivity failed on identical terms for {n}"
    | .ok _ => pure ()
    match checked.toKernelEnv.addDeclCore 0 (test goal) none with
    | .ok _ => throwError "Reflexivity worked on swapped terms for {n}"
    | .error _ => failsRefl := failsRefl.push n.toString
  unless failsRefl.size == 5 do throwError "Expected five comparisons"
  let mut failures := #[]
  for n in names do
    let some (.thmInfo old) := env.checked.get.find? n | throwError "Missing target {n}"
    let missing := old.type.getUsedConstants.toList.filter fun m => (checked.checked.get.find? m).isNone
    let test := Declaration.defnDecl {
      name := `BoundaryProbe.original
      type := mkSort .zero
      levelParams := old.levelParams
      value := old.type
      hints := .abbrev
      safety := .safe }
    match checked.toKernelEnv.addDeclCore 0 test none with
    | .ok _ => throwError "Previously blocked statement checked {n}"
    | .error _ =>
      if missing.isEmpty then throwError "All references available {n}"
      failures := failures.push (toJson #[toJson n.toString,named missing])
  let some (.thmInfo sound) := env.checked.get.find? `Concise.QuotientBoundary.unionIff
    | throwError "No equivalence"
  let bad := Declaration.thmDecl { sound with name := `BoundaryProbe.bad, value := mkSort .zero }
  match checked.toKernelEnv.addDeclCore 0 bad none with
  | .ok _ => throwError "Corrupted equivalence accepted"
  | .error _ => IO.println "Corrupted equivalence rejected"
  let result := Json.mkObj [("reflexivity_rejected",toJson failsRefl), ("table", Json.arr table), ("roots", Json.arr summary),
    ("checked", toJson checked.constants.toList.length), ("trust",toJson checked.header.trustLevel.toNat),
    ("imports",toJson checked.header.moduleNames.size), ("blocked", Json.arr failures)]
  IO.println ("FRONTIER " ++ result.compress)
"""
    code=code.replace('QUOTIENTHELPERS',' '.join(supporting_quotients(d)))
    code=code.replace("SUPPORT"," ".join(targets(d,r))).replace("TARGETS"," ".join(names))
    code=code.replace("FRESH"," ".join(roots)).replace("PROBES",', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in probes))
    supportNames=template.split('types.keys ++ [',1)[1].split(']) blocked false',1)[0]
    code=code.replace('RECORDS',supportNames)
    code+="""
  let allProofs := (input.toList.filter fun (_, c) => kindOf c == "theorem").length
"""
    code+=template[template.index('  -- Rebuild the receipts'):].replace('roots.all (fun n => recorded.contains n)','roots.all (fun n => kindOf input[n]! != "theorem" || recorded.contains n)')
    return body+code

def review(a,d,r):
    require(a['trust']==a['imports']==0,'kernel configuration')
    rows=dict(a['table'])
    require(set(targets(d,r))<=rows.keys() and rows.keys().isdisjoint(AX) and
            {m for m,k in rows.items() if k=='quotient'}==set(QUOT),'constants')
    require(len(a['roots'])==146 and all(not ax and t.strip() for m,k,t,ax in a['roots']),'root scans')
    require(set(a['reflexivity_rejected'])=={NS+'witness'+x for x in ('Mem','Nodup','Cons','Union','Erase')},'swapped representatives')
    proofs=sum(k=='theorem' for k in rows.values())
    require(len(a['memberships'])==3 and all(any(
            line.startswith(f'Verified {proofs} {tag} memberships each') and
            'universally under WholeComparison' in line for line in a['memberships'])
            for tag in ('verified-bit','first-step and all radial fixed-state','finite-depth')),
            'proof memberships')
    blocked=dict(a['blocked'])
    require(len(blocked)==len(a['blocked'])==2334 and blocked.keys()==set(r)-{SOLE},'all statements')
    for n,ms in blocked.items():
        require(ms and sorted(ms)==sorted(m for m in r[n] if d[m][2]),n+' blocked references')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--save',action='store_true')
    opt=parser.parse_args()
    p=baseline()
    d,r=graph(p)
    text=source(p,d,r)
    out=run(text,p)
    require('Corrupted equivalence rejected' in out,'negative control')
    reports=[json.loads(l[9:]) for l in out.splitlines() if l.startswith('FRONTIER ')]
    a,=reports
    a['memberships']=[line for line in out.splitlines() if ' memberships each ' in line]
    review(a,d,r)
    a.update(control_rejected=True,input_sha256=sha(text.encode()))
    for filename,data in [('boundary-input.txt',text),('boundary-audit.json',dump(a))]:
        if opt.save: (HERE/filename).write_text(data)
        else: require((HERE/filename).read_text()==data,filename)
    print('Quotient primitives replayed with',a['checked'],'checked constants. All',len(a['blocked']),'historical statements still have unresolved dependencies.')

