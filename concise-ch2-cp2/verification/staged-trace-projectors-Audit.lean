import Lean
import Concise.TraceProjectorDraft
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
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.TraceProjectorDraft.projector_discarded, #[`Concise.TraceProjectorDraft.projector_action, `Concise.TraceProjectorDraft.rankOne_action, `Concise.QuadranceSpread.discarded_eq, `Matrix.vecMulVec_mulVec], #[`sorryAx]),
(`Concise.TraceProjectorDraft.projector_of_same_ray, #[`Concise.TraceProjectorDraft.projector_scale, `Projectivization.mk_eq_mk_iff, `Concise.HermitianCycles.signedHermitian_smul], #[`sorryAx]),
(`Concise.TraceProjectorDraft.projector_descent, #[`Concise.TraceProjectorDraft.projector_of_same_ray, `Concise.TraceProjectorDraft.projector_idempotent, `Concise.TraceProjectorDraft.projector_trace, `Concise.TraceProjectorDraft.centered_trace, `Concise.TraceProjectorDraft.projector_selfAdjoint, `Concise.TraceProjectorDraft.centered_selfAdjoint, `Concise.TraceProjectorDraft.imaginary_centered_specialUnitary], #[`sorryAx]),
(`Concise.TraceProjectorDraft.pair_modulus_as_projector_trace, #[`Concise.TraceProjectorDraft.projector_pair_trace, `Concise.TraceProjectorDraft.centered_pair_trace, `Concise.TraceProjectorDraft.rankOne_mul, `Concise.TraceProjectorDraft.rankOne_trace, `Concise.QuadranceSpread.pair_product, `Matrix.trace_vecMulVec], #[`sorryAx]),
(`Concise.TraceProjectorDraft.triangle_projector_trace, #[`Concise.TraceProjectorDraft.rankOne_mul, `Concise.TraceProjectorDraft.rankOne_trace, `Concise.HermitianCycles.omega, `Drk.FPL.KernelTriplePhase.normalizedTriple, `Matrix.trace_vecMulVec], #[`sorryAx])]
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
  IO.FS.writeFile "/private/tmp/CH2TraceProjectors/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless owner == `Concise.TraceProjectorDraft do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2TraceProjectors/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end TraceAudit
#check Concise.TraceProjectorDraft.Operator
#check Concise.TraceProjectorDraft.dualRow
#check Concise.TraceProjectorDraft.rankOne
#check Concise.TraceProjectorDraft.projector
#check Concise.TraceProjectorDraft.centered
#check Concise.TraceProjectorDraft.SelfAdjoint
#check Concise.TraceProjectorDraft.SpecialUnitaryCondition
#check Concise.TraceProjectorDraft.dualRow_dot
#check Concise.TraceProjectorDraft.dot_dualRow
#check Concise.TraceProjectorDraft.rankOne_action
#check Concise.TraceProjectorDraft.rankOne_trace
#check Concise.TraceProjectorDraft.rankOne_mul
#check Concise.TraceProjectorDraft.projector_action
#check Concise.TraceProjectorDraft.projector_discarded
#check Concise.TraceProjectorDraft.projector_idempotent
#check Concise.TraceProjectorDraft.projector_trace
#check Concise.TraceProjectorDraft.centered_trace
#check Concise.TraceProjectorDraft.projector_scale
#check Concise.TraceProjectorDraft.projector_selfAdjoint
#check Concise.TraceProjectorDraft.centered_selfAdjoint
#check Concise.TraceProjectorDraft.imaginary_centered_specialUnitary
#check Concise.TraceProjectorDraft.projector_pair_trace
#check Concise.TraceProjectorDraft.centered_pair_trace
#check Concise.TraceProjectorDraft.nonisotropic_ne_zero
#check Concise.TraceProjectorDraft.projector_of_same_ray
#check Concise.TraceProjectorDraft.projector_descent
#check Concise.TraceProjectorDraft.pair_modulus_as_projector_trace
#check Concise.TraceProjectorDraft.triangle_projector_trace
