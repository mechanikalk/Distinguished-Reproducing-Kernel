import Lean
import Concise.GenericTraceProjectorDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace TraceAudit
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
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.GenericTraceProjectorDraft.projector_descent, #[`Concise.GenericTraceProjectorDraft.projector_of_same_ray, `Concise.GenericTraceProjectorDraft.projector_idempotent, `Concise.GenericTraceProjectorDraft.projector_trace, `Concise.GenericTraceProjectorDraft.centered_trace, `Concise.GenericTraceProjectorDraft.projector_selfAdjoint, `Concise.GenericTraceProjectorDraft.centered_selfAdjoint, `Concise.GenericTraceProjectorDraft.imaginary_centered_specialUnitary, `LinearMap.trace_smulRight, `Projectivization.mk_eq_mk_iff], #[`Concise.TraceProjectorDraft.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree, `sorryAx]),
(`Concise.GenericTraceProjectorDraft.pair_modulus_as_projector_trace, #[`Concise.GenericTraceProjectorDraft.projector_pair_trace, `Concise.GenericTraceProjectorDraft.centered_pair_trace, `Concise.GenericTraceProjectorDraft.rankOne_mul, `Concise.GenericTraceProjectorDraft.rankOne_trace, `LinearMap.trace_smulRight, `Concise.ArbitraryHermitianGeometry.pairModulus], #[`Concise.TraceProjectorDraft.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree, `sorryAx]),
(`Concise.GenericTraceProjectorDraft.projector_form_scale, #[`Concise.GenericTraceProjectorDraft.projector_action], #[`Concise.TraceProjectorDraft.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree, `sorryAx]),
(`Concise.GenericTraceProjectorDraft.signed_matrix_projector, #[`Concise.GenericTraceProjectorDraft.signedForm_apply, `Concise.GenericTraceProjectorDraft.projector_action, `Concise.TraceProjectorDraft.projector_action, `Matrix.toLin'_apply], #[`sorryAx]),
(`Concise.GenericTraceProjectorDraft.signed_matrix_centered, #[`Concise.GenericTraceProjectorDraft.signed_matrix_projector, `Concise.GenericTraceProjectorDraft.centered, `Concise.TraceProjectorDraft.centered], #[`sorryAx])]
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
  IO.FS.writeFile "/private/tmp/CH2TraceProjectors/generic-routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless owner == `Concise.GenericTraceProjectorDraft do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2TraceProjectors/generic-owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end TraceAudit
#check Concise.GenericTraceProjectorDraft.functional
#check Concise.GenericTraceProjectorDraft.rankOne
#check Concise.GenericTraceProjectorDraft.projector
#check Concise.GenericTraceProjectorDraft.centered
#check Concise.GenericTraceProjectorDraft.SelfAdjoint
#check Concise.GenericTraceProjectorDraft.SpecialUnitaryCondition
#check Concise.GenericTraceProjectorDraft.rankOne_action
#check Concise.GenericTraceProjectorDraft.projector_action
#check Concise.GenericTraceProjectorDraft.rankOne_mul
#check Concise.GenericTraceProjectorDraft.projector_idempotent
#check Concise.GenericTraceProjectorDraft.projector_scale
#check Concise.GenericTraceProjectorDraft.projector_form_scale
#check Concise.GenericTraceProjectorDraft.nonisotropic_ne_zero
#check Concise.GenericTraceProjectorDraft.projector_of_same_ray
#check Concise.GenericTraceProjectorDraft.projector_selfAdjoint
#check Concise.GenericTraceProjectorDraft.centered_selfAdjoint
#check Concise.GenericTraceProjectorDraft.rankOne_trace
#check Concise.GenericTraceProjectorDraft.projector_trace
#check Concise.GenericTraceProjectorDraft.centered_trace
#check Concise.GenericTraceProjectorDraft.imaginary_centered_specialUnitary
#check Concise.GenericTraceProjectorDraft.projector_pair_trace
#check Concise.GenericTraceProjectorDraft.centered_pair_trace
#check Concise.GenericTraceProjectorDraft.projector_descent
#check Concise.GenericTraceProjectorDraft.pair_modulus_as_projector_trace
#check Concise.GenericTraceProjectorDraft.signedForm
#check Concise.GenericTraceProjectorDraft.signedForm_apply
#check Concise.GenericTraceProjectorDraft.signedForm_hermitian
#check Concise.GenericTraceProjectorDraft.signed_matrix_projector
#check Concise.GenericTraceProjectorDraft.signed_matrix_centered
