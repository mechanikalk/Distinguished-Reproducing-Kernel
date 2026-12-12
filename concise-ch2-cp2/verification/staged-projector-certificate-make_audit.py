from pathlib import Path
import json,re
p=Path('/private/tmp/CH2ProjectorCertificate')
old=Path('/private/tmp/CH2TraceProjectors/Audit.lean').read_text();helper=old[old.index('def direct'):old.index('run_cmd do')]
C='Concise.ProjectorCertificateCoreDraft.';S='Concise.ProjectorCertificateSemanticsDraft.';P='Concise.ProjectorCertificateSolutionDraft.'
old_identities=['Concise.TraceProjectors.rankOne_mul','Concise.GenericTraceProjectors.rankOne_mul','Matrix.vecMulVec_mul_vecMulVec','Matrix.vecMulVec_mul','Matrix.mul_vecMulVec','Concise.TraceProjectors.projector_idempotent','Concise.GenericTraceProjectors.projector_idempotent','sorryAx']
fixed=[C+'accepted',C+'certificate_infers',S+'code_accepted']
routes=[
(C+'accepted',[C+'certificate_infers','Concise.ProductCertificateCore.certificateFor_infers_of_checked','Concise.CubicCheckerCore.check_of_infer'],old_identities),
(S+'formula_of_accepted',['Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number','Concise.CubicCheckerBridge.sentence_meaning'],old_identities+fixed),
(S+'factor_of_formula',['Concise.ProjectiveInterpretation.complex_product_of_formula','Concise.ProductCertificateCore.product_of_formula','Concise.ProductCertificateCore.permutation_of_formula'],old_identities+fixed),
(S+'outer_product_of_accepted',[S+'formula_of_accepted',S+'factor_of_formula',S+'outer_product_from_factors','Matrix.vecMulVec','dotProduct','Finset.sum_congr','Finset.sum_mul'],old_identities+fixed),
(S+'rankOne_of_accepted',[S+'formula_of_accepted',S+'factor_of_formula',S+'rankOne_from_factors',S+'outer_product_from_factors','Concise.TraceProjectors.dualRow_dot'],old_identities+fixed),
(S+'projector_idempotent_of_accepted',[S+'formula_of_accepted',S+'factor_of_formula',S+'projector_idempotent_from_factors',S+'projector_product_from_factors',S+'outer_product_from_factors'],old_identities+fixed),
(P+'factor_of_member',[P+'packet_products','Concise.CarriedCertificate.product_of_member','Concise.CarriedInterpretation.interpretation','Concise.CarriedInterpretation.readout_evaluate','Concise.ProductSolution.product_of_accepted'],old_identities+fixed),
(P+'outer_product_of_member',[P+'factor_of_member',S+'outer_product_from_factors','Matrix.vecMulVec','dotProduct','Finset.sum_congr','Finset.sum_mul'],old_identities+fixed),
(P+'rankOne_of_member',[P+'factor_of_member',S+'rankOne_from_factors',S+'outer_product_from_factors','Concise.TraceProjectors.dualRow_dot'],old_identities+fixed),
(P+'projector_idempotent_of_member',[P+'factor_of_member',S+'projector_idempotent_from_factors',S+'projector_product_from_factors',S+'outer_product_from_factors'],old_identities+fixed),
(P+'stored_rankOne',[P+'rankOne_of_member',P+'storedVector','Concise.StoredFactorTransport.packetValues'],old_identities+fixed),
(P+'algebra_in_history',[P+'stored_rankOne',P+'storedVector_nat',P+'stored_section',P+'projector_idempotent_of_member','Concise.CarriedCertificate.packet_at_eq_orbit'],old_identities+fixed),
(P+'solution_member_history',[P+'algebra_in_history',P+'solution_member',S+'code_accepted',C+'accepted','Concise.MemberGeometry.packet_history'],old_identities)]
rows=[dict(root=root,required=req,forbidden=forbid) for root,req,forbid in routes]
(p/'route-config.json').write_text(json.dumps(rows,indent=2))
def arr(xs):return '#['+', '.join('`'+n for n in xs)+']'
entries=['(`'+r['root']+', '+arr(r['required'])+', '+arr(r['forbidden'])+')' for r in rows]
body='''import Lean
import Concise.ProjectorCertificateSolutionDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorCertificateAudit
'''+helper+'''
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name × Array Name) := #[ENTRIES]
  let mut rows : Array Json := #[]
  for (root, required, forbidden) in checks do
    unless (env.checked.get.find? root).isSome do throwError "Missing root {root}"
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in forbidden do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),
      ("closure_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificate/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.ProjectorCertificateCoreDraft,
    `Concise.ProjectorCertificateSemanticsDraft,`Concise.ProjectorCertificateSolutionDraft]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms name
    if owner == `Concise.ProjectorCertificateCoreDraft && !axioms.isEmpty then
      throwError "Core axiom leak {name}: {axioms}"
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {name}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificate/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end ProjectorCertificateAudit
'''.replace('ENTRIES',',\n'.join(entries))
count=0
for stem in ['ProjectorCertificateCoreDraft','ProjectorCertificateSemanticsDraft','ProjectorCertificateSolutionDraft']:
 names=re.findall(r'^(?:def|abbrev|theorem)\s+(\w+)',(p/'Concise'/f'{stem}.lean').read_text(),re.M);count+=len(names)
 body+='\n'.join('#check Concise.'+stem+'.'+n for n in names)+'\n'
(p/'Audit.lean').write_text(body);print('routes',len(rows),'signature queries',count)
