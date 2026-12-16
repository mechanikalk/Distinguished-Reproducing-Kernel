from archive import *
import argparse

PARENT=('Foundation.lean','Sequence.lean','Arithmetic.lean','Products.lean','Sums.lean','Order.lean','Units.lean','Signed.lean','Fraction.lean','Rules.lean','Compare.lean','OrderRules.lean','Instances.lean','Constants.lean','Historical.lean','Cubic.lean','Boundary.lean','Continuity.lean','Consequences.lean')
PARENT+=('Extensionality.lean','Decrease.lean','Decoding.lean','Cauchy.lean','RealRead.lean','Homomorphisms.lean','Observation.lean','SectionLaws.lean','ThreeRules.lean',)
PARENT+=('Semilinear.lean','Ordered.lean','Enumeration.lean','Internal.lean','UnitGroup.lean','Stable.lean','OrderTests.lean','Simultaneous.lean','Permutations.lean','Four.lean')
FILES=('Vanishing.lean','Bounds.lean','Order.lean','Membership.lean','BooleanEquality.lean','DoubleNegation.lean','Completion.lean','Residue.lean')
NS='Concise.Front.'

def plan(p,d,r):
    text='\n'.join([p['scripts'][n] for n in PARENT]+[(HERE/n).read_text() for n in FILES])
    require(not re.search(r'\b(sorry|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b',text),'source')
    roots=[NS+n for n in re.findall(r'^(?:theorem|def|abbrev) (\w+) ',text,re.M)]
    fixes={old:NS+cur for cur,old in re.findall(r'^theorem (\w+) : oldType% ([^ ]+)',text,re.M)}
    boundaries={old:NS+cur for cur,old in re.findall(r'^def (\w+) : Prop := oldType% (\S+)$',text,re.M)}
    fixes.update({old:NS+cur for cur,old in re.findall(r'^theorem (\w+) : hiddenType% "([^"]+)"',text,re.M)})
    boundaries.update({old:NS+cur for cur,old in re.findall(r'^def (\w+) : Prop := hiddenType% "([^"]+)"',text,re.M)})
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
    last=p['scalars']['selection']
    new_support=sorted(set(supported)-set(last['supported']))
    residual_by_axiom={n:sorted(set(d[n][1])&dirty) for n in boundaries if n in d and
        n in allrefs and set(d[n][1])&dirty and set(d[n][1])&dirty<=set(AX)}
    return dict(new_support=new_support,residual_by_axiom=residual_by_axiom,groups=dict(grouped),roots=roots,fixes=fixes,helper=helper,common=sorted(common-dirty),supported=supported,
                boundaries=boundaries,blocked=blocked,common_remaining=sorted(common&dirty),
                body=re.sub(r'^import .*\n','',text,flags=re.M))

def source(p,s):
    prior=p['test']
    body=p['replay'].split('private def LegacyCapture.')[0]+s['body']
    body+='\nset_option maxRecDepth 16000\nset_option maxHeartbeats 0\nopen Lean\n'
    body+=prior[prior.index('private def named'):prior.index('  let supported := (')]
    body+="""
  let roots := ("NEW".splitOn " ").toArray.map String.toName
  let supported := ("HELPERS".splitOn " ").toArray.map String.toName
  let fixes : List (Name × Name) := #[FIXES].toList
  let boundaries : List (Name × Name) := #[BOUNDARIES].toList
"""
    body=body.replace('NEW',' '.join(s['roots'])).replace('HELPERS',' '.join(s['supported']))
    body=body.replace('BOUNDARIES',', '.join('('+chr(96)+n+', '+chr(96)+m+')' for n,m in s['boundaries'].items()))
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
  let result := Json.mkObj [("table", Json.arr table), ("roots", Json.arr summary),
    ("boundaries", toJson boundaries.length), ("checked", toJson checked.constants.toList.length), ("trust",toJson checked.header.trustLevel.toNat),
    ("imports",toJson checked.header.moduleNames.size)]
  IO.println ("FRONTIER " ++ result.compress)

"""
    body+=prior[prior.index('  let allProofs :='):]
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
             archive=PIN,memberships=logs[1:],sources={f:sha((HERE/f).read_bytes()) for f in (*FILES,'archive.py','replay_support.py')})
    print('\n'.join(logs),flush=True)
    for f,content in [('support-input.txt',text),('support-audit.json',dump(a)),('support-replay.log','\n'.join(logs)+'\n')]:
        if args.save: (HERE/f).write_text(content)
        else: require((HERE/f).read_text()==content,f)
