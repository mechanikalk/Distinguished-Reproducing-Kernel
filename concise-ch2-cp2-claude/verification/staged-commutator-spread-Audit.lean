import Lean
import Concise.CommutatorSpreadDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace CommutatorDraftAudit
def direct (env : Environment) (name : Name) : Array Name :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => v.type.getUsedConstants
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some (.ctorInfo v) => v.type.getUsedConstants
  | some (.recInfo v) => v.type.getUsedConstants
  | some (.inductInfo v) => v.type.getUsedConstants ++ v.ctors.toArray
  | _ => #[]
def reachable (env : Environment) (root : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    pending := pending ++ direct env name
  return seen



run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.CommutatorSpreadDraft.commutator_square_trace, #[`Concise.GenericTraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_trace, `Concise.GenericTraceProjectors.projector, `Concise.GenericTraceProjectors.functional, `Concise.ArbitraryHermitianGeometry.pairModulus], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpreadDraft.commutator_spread_formula, #[`Concise.CommutatorSpreadDraft.commutator_square_trace, `Concise.CommutatorSpreadDraft.commutator_spread, `Concise.GenericTraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_trace], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpreadDraft.commutatorSpread_of_same_rays, #[`Concise.CommutatorSpreadDraft.commutator_of_same_rays, `Concise.GenericTraceProjectors.projector_of_same_ray, `Concise.GenericTraceProjectors.projector_scale], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpreadDraft.commutatorSpread_form_scale, #[`Concise.CommutatorSpreadDraft.commutator_form_scale, `Concise.GenericTraceProjectors.projector_form_scale], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpreadDraft.matrix_commutator_square_trace, #[`Concise.CommutatorSpreadDraft.matrixCommutator_toLin, `Concise.GenericTraceProjectors.signed_matrix_projector, `Matrix.trace_toLin'_eq, `Concise.CommutatorSpreadDraft.commutator_square_trace, `Concise.GenericTraceProjectors.rankOne_mul], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpreadDraft.compact_spread, #[`Concise.CommutatorSpreadDraft.matrix_spread, `Concise.CommutatorSpreadDraft.matrix_commutator_square_trace], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember]),
(`Concise.CommutatorSpreadDraft.noncompact_interior_spread, #[`Concise.CommutatorSpreadDraft.matrix_spread, `Concise.HyperbolicPositiveCone.positive_diagonal_ne_zero, `Concise.HyperbolicPositiveCone.positive_affineLift_iff, `Concise.CommutatorSpreadDraft.commutator_square_trace], #[`Concise.TraceProjectors.triangle_projector_trace, `Concise.SolutionMembership.ProofMember])]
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
  IO.FS.writeFile "/private/tmp/CH2NextProjectorSource/routes.json" (Json.arr rows).pretty
  logInfo m!"Verified {rows.size} actual dependency routes"
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless owner == `Concise.CommutatorSpreadDraft do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2NextProjectorSource/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end CommutatorDraftAudit
#check Concise.CommutatorSpreadDraft.commutator
#print axioms Concise.CommutatorSpreadDraft.commutator
#check Concise.CommutatorSpreadDraft.commutatorSpread
#print axioms Concise.CommutatorSpreadDraft.commutatorSpread
#check Concise.CommutatorSpreadDraft.commutator_square_trace
#print axioms Concise.CommutatorSpreadDraft.commutator_square_trace
#check Concise.CommutatorSpreadDraft.commutator_spread
#print axioms Concise.CommutatorSpreadDraft.commutator_spread
#check Concise.CommutatorSpreadDraft.commutator_spread_formula
#print axioms Concise.CommutatorSpreadDraft.commutator_spread_formula
#check Concise.CommutatorSpreadDraft.commutator_of_same_rays
#print axioms Concise.CommutatorSpreadDraft.commutator_of_same_rays
#check Concise.CommutatorSpreadDraft.commutatorSpread_of_same_rays
#print axioms Concise.CommutatorSpreadDraft.commutatorSpread_of_same_rays
#check Concise.CommutatorSpreadDraft.commutator_form_scale
#print axioms Concise.CommutatorSpreadDraft.commutator_form_scale
#check Concise.CommutatorSpreadDraft.commutatorSpread_form_scale
#print axioms Concise.CommutatorSpreadDraft.commutatorSpread_form_scale
#check Concise.CommutatorSpreadDraft.matrixCommutator
#print axioms Concise.CommutatorSpreadDraft.matrixCommutator
#check Concise.CommutatorSpreadDraft.matrixSpread
#print axioms Concise.CommutatorSpreadDraft.matrixSpread
#check Concise.CommutatorSpreadDraft.matrixCommutator_toLin
#print axioms Concise.CommutatorSpreadDraft.matrixCommutator_toLin
#check Concise.CommutatorSpreadDraft.signed_pairModulus
#print axioms Concise.CommutatorSpreadDraft.signed_pairModulus
#check Concise.CommutatorSpreadDraft.matrix_commutator_square_trace
#print axioms Concise.CommutatorSpreadDraft.matrix_commutator_square_trace
#check Concise.CommutatorSpreadDraft.matrix_spread
#print axioms Concise.CommutatorSpreadDraft.matrix_spread
#check Concise.CommutatorSpreadDraft.compact_spread
#print axioms Concise.CommutatorSpreadDraft.compact_spread
#check Concise.CommutatorSpreadDraft.noncompact_interior_spread
#print axioms Concise.CommutatorSpreadDraft.noncompact_interior_spread
