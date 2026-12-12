import Lean
import Concise.ClosedProjectorCycles
import Concise.ClosedProjectorCyclesDraft
set_option maxHeartbeats 0
open Lean Elab Command
namespace ProjectorIntegrationAudit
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


def renameName (n : Name) : Name :=
  let n := n.replacePrefix `Concise.GenericTraceProjectorDraft `Concise.GenericTraceProjectors
  let n := n.replacePrefix `Concise.TraceProjectorDraft `Concise.TraceProjectors
  n.replacePrefix `Concise.ClosedProjectorCyclesDraft `Concise.ClosedProjectorCycles

def renameType (e : Expr) : Expr :=
  Expr.replace (fun x => match x with
    | .const n us => some (.const (renameName n) us)
    | _ => none) e

run_cmd do
  let env ← getEnv
  let pairs : Array (Name × Name) := #[(`Concise.TraceProjectorDraft.Operator, `Concise.TraceProjectors.Operator),
(`Concise.TraceProjectorDraft.dualRow, `Concise.TraceProjectors.dualRow),
(`Concise.TraceProjectorDraft.rankOne, `Concise.TraceProjectors.rankOne),
(`Concise.TraceProjectorDraft.projector, `Concise.TraceProjectors.projector),
(`Concise.TraceProjectorDraft.centered, `Concise.TraceProjectors.centered),
(`Concise.TraceProjectorDraft.SelfAdjoint, `Concise.TraceProjectors.SelfAdjoint),
(`Concise.TraceProjectorDraft.SpecialUnitaryCondition, `Concise.TraceProjectors.SpecialUnitaryCondition),
(`Concise.TraceProjectorDraft.dualRow_dot, `Concise.TraceProjectors.dualRow_dot),
(`Concise.TraceProjectorDraft.dot_dualRow, `Concise.TraceProjectors.dot_dualRow),
(`Concise.TraceProjectorDraft.rankOne_action, `Concise.TraceProjectors.rankOne_action),
(`Concise.TraceProjectorDraft.rankOne_trace, `Concise.TraceProjectors.rankOne_trace),
(`Concise.TraceProjectorDraft.rankOne_mul, `Concise.TraceProjectors.rankOne_mul),
(`Concise.TraceProjectorDraft.projector_action, `Concise.TraceProjectors.projector_action),
(`Concise.TraceProjectorDraft.projector_discarded, `Concise.TraceProjectors.projector_discarded),
(`Concise.TraceProjectorDraft.projector_idempotent, `Concise.TraceProjectors.projector_idempotent),
(`Concise.TraceProjectorDraft.projector_trace, `Concise.TraceProjectors.projector_trace),
(`Concise.TraceProjectorDraft.centered_trace, `Concise.TraceProjectors.centered_trace),
(`Concise.TraceProjectorDraft.projector_scale, `Concise.TraceProjectors.projector_scale),
(`Concise.TraceProjectorDraft.projector_selfAdjoint, `Concise.TraceProjectors.projector_selfAdjoint),
(`Concise.TraceProjectorDraft.centered_selfAdjoint, `Concise.TraceProjectors.centered_selfAdjoint),
(`Concise.TraceProjectorDraft.imaginary_centered_specialUnitary, `Concise.TraceProjectors.imaginary_centered_specialUnitary),
(`Concise.TraceProjectorDraft.projector_pair_trace, `Concise.TraceProjectors.projector_pair_trace),
(`Concise.TraceProjectorDraft.centered_pair_trace, `Concise.TraceProjectors.centered_pair_trace),
(`Concise.TraceProjectorDraft.nonisotropic_ne_zero, `Concise.TraceProjectors.nonisotropic_ne_zero),
(`Concise.TraceProjectorDraft.projector_of_same_ray, `Concise.TraceProjectors.projector_of_same_ray),
(`Concise.TraceProjectorDraft.projector_descent, `Concise.TraceProjectors.projector_descent),
(`Concise.TraceProjectorDraft.pair_modulus_as_projector_trace, `Concise.TraceProjectors.pair_modulus_as_projector_trace),
(`Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.TraceProjectors.triangle_projector_trace),
(`Concise.GenericTraceProjectorDraft.functional, `Concise.GenericTraceProjectors.functional),
(`Concise.GenericTraceProjectorDraft.rankOne, `Concise.GenericTraceProjectors.rankOne),
(`Concise.GenericTraceProjectorDraft.projector, `Concise.GenericTraceProjectors.projector),
(`Concise.GenericTraceProjectorDraft.centered, `Concise.GenericTraceProjectors.centered),
(`Concise.GenericTraceProjectorDraft.SelfAdjoint, `Concise.GenericTraceProjectors.SelfAdjoint),
(`Concise.GenericTraceProjectorDraft.SpecialUnitaryCondition, `Concise.GenericTraceProjectors.SpecialUnitaryCondition),
(`Concise.GenericTraceProjectorDraft.rankOne_action, `Concise.GenericTraceProjectors.rankOne_action),
(`Concise.GenericTraceProjectorDraft.projector_action, `Concise.GenericTraceProjectors.projector_action),
(`Concise.GenericTraceProjectorDraft.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_mul),
(`Concise.GenericTraceProjectorDraft.projector_idempotent, `Concise.GenericTraceProjectors.projector_idempotent),
(`Concise.GenericTraceProjectorDraft.projector_scale, `Concise.GenericTraceProjectors.projector_scale),
(`Concise.GenericTraceProjectorDraft.projector_form_scale, `Concise.GenericTraceProjectors.projector_form_scale),
(`Concise.GenericTraceProjectorDraft.nonisotropic_ne_zero, `Concise.GenericTraceProjectors.nonisotropic_ne_zero),
(`Concise.GenericTraceProjectorDraft.projector_of_same_ray, `Concise.GenericTraceProjectors.projector_of_same_ray),
(`Concise.GenericTraceProjectorDraft.projector_selfAdjoint, `Concise.GenericTraceProjectors.projector_selfAdjoint),
(`Concise.GenericTraceProjectorDraft.centered_selfAdjoint, `Concise.GenericTraceProjectors.centered_selfAdjoint),
(`Concise.GenericTraceProjectorDraft.rankOne_trace, `Concise.GenericTraceProjectors.rankOne_trace),
(`Concise.GenericTraceProjectorDraft.projector_trace, `Concise.GenericTraceProjectors.projector_trace),
(`Concise.GenericTraceProjectorDraft.centered_trace, `Concise.GenericTraceProjectors.centered_trace),
(`Concise.GenericTraceProjectorDraft.imaginary_centered_specialUnitary, `Concise.GenericTraceProjectors.imaginary_centered_specialUnitary),
(`Concise.GenericTraceProjectorDraft.projector_pair_trace, `Concise.GenericTraceProjectors.projector_pair_trace),
(`Concise.GenericTraceProjectorDraft.centered_pair_trace, `Concise.GenericTraceProjectors.centered_pair_trace),
(`Concise.GenericTraceProjectorDraft.projector_descent, `Concise.GenericTraceProjectors.projector_descent),
(`Concise.GenericTraceProjectorDraft.pair_modulus_as_projector_trace, `Concise.GenericTraceProjectors.pair_modulus_as_projector_trace),
(`Concise.GenericTraceProjectorDraft.signedForm, `Concise.GenericTraceProjectors.signedForm),
(`Concise.GenericTraceProjectorDraft.signedForm_apply, `Concise.GenericTraceProjectors.signedForm_apply),
(`Concise.GenericTraceProjectorDraft.signedForm_hermitian, `Concise.GenericTraceProjectors.signedForm_hermitian),
(`Concise.GenericTraceProjectorDraft.signed_matrix_projector, `Concise.GenericTraceProjectors.signed_matrix_projector),
(`Concise.GenericTraceProjectorDraft.signed_matrix_centered, `Concise.GenericTraceProjectors.signed_matrix_centered),
(`Concise.ClosedProjectorCyclesDraft.reverseProduct, `Concise.ClosedProjectorCycles.reverseProduct),
(`Concise.ClosedProjectorCyclesDraft.openEdges, `Concise.ClosedProjectorCycles.openEdges),
(`Concise.ClosedProjectorCyclesDraft.diagonals, `Concise.ClosedProjectorCycles.diagonals),
(`Concise.ClosedProjectorCyclesDraft.closedCycle, `Concise.ClosedProjectorCycles.closedCycle),
(`Concise.ClosedProjectorCyclesDraft.reverseProduct_succ, `Concise.ClosedProjectorCycles.reverseProduct_succ),
(`Concise.ClosedProjectorCyclesDraft.openEdges_succ, `Concise.ClosedProjectorCycles.openEdges_succ),
(`Concise.ClosedProjectorCyclesDraft.diagonals_succ, `Concise.ClosedProjectorCycles.diagonals_succ),
(`Concise.ClosedProjectorCyclesDraft.reverseProduct_rankOne, `Concise.ClosedProjectorCycles.reverseProduct_rankOne),
(`Concise.ClosedProjectorCyclesDraft.closedCycle_eq_close, `Concise.ClosedProjectorCycles.closedCycle_eq_close),
(`Concise.ClosedProjectorCyclesDraft.closedCycle_form_scale, `Concise.ClosedProjectorCycles.closedCycle_form_scale),
(`Concise.ClosedProjectorCyclesDraft.reverseProduct_form_scale, `Concise.ClosedProjectorCycles.reverseProduct_form_scale),
(`Concise.ClosedProjectorCyclesDraft.trace_reverseProduct, `Concise.ClosedProjectorCycles.trace_reverseProduct),
(`Concise.ClosedProjectorCyclesDraft.closed_cycle_projector_trace, `Concise.ClosedProjectorCycles.closed_cycle_projector_trace),
(`Concise.ClosedProjectorCyclesDraft.reverseMatrixProduct, `Concise.ClosedProjectorCycles.reverseMatrixProduct),
(`Concise.ClosedProjectorCyclesDraft.reverseMatrixProduct_toLin, `Concise.ClosedProjectorCycles.reverseMatrixProduct_toLin),
(`Concise.ClosedProjectorCyclesDraft.actual_cycle_eq_generic, `Concise.ClosedProjectorCycles.actual_cycle_eq_generic),
(`Concise.ClosedProjectorCyclesDraft.matrix_cycle_trace, `Concise.ClosedProjectorCycles.matrix_cycle_trace),
(`Concise.ClosedProjectorCyclesDraft.affine_closed_cycle_projector_trace, `Concise.ClosedProjectorCycles.affine_closed_cycle_projector_trace)]
  let mut rows : Array Json := #[]
  for (oldName, newName) in pairs do
    let some oldInfo := env.checked.get.find? oldName | throwError "Missing old {oldName}"
    let some newInfo := env.checked.get.find? newName | throwError "Missing new {newName}"
    unless oldInfo.levelParams == newInfo.levelParams do
      throwError "Changed universe parameters {oldName} -> {newName}"
    unless renameType oldInfo.type == newInfo.type do
      throwError "Changed raw signature {oldName} -> {newName}"
    rows := rows.push (Json.mkObj [("old",toJson oldName.toString),
      ("canonical",toJson newName.toString), ("raw_type_equal_after_namespace_rename",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ProjectorIntegration/signature-comparison.json" (Json.arr rows).pretty
  logInfo m!"Compared {rows.size} raw compiled signatures"
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.TraceProjectors.projector_discarded, #[`Concise.TraceProjectors.projector_action, `Concise.TraceProjectors.rankOne_action, `Concise.QuadranceSpread.discarded_eq, `Matrix.vecMulVec_mulVec], #[`sorryAx]),
(`Concise.TraceProjectors.projector_of_same_ray, #[`Concise.TraceProjectors.projector_scale, `Projectivization.mk_eq_mk_iff, `Concise.HermitianCycles.signedHermitian_smul], #[`sorryAx]),
(`Concise.TraceProjectors.projector_descent, #[`Concise.TraceProjectors.projector_of_same_ray, `Concise.TraceProjectors.projector_idempotent, `Concise.TraceProjectors.projector_trace, `Concise.TraceProjectors.centered_trace, `Concise.TraceProjectors.projector_selfAdjoint, `Concise.TraceProjectors.centered_selfAdjoint, `Concise.TraceProjectors.imaginary_centered_specialUnitary], #[`sorryAx]),
(`Concise.TraceProjectors.pair_modulus_as_projector_trace, #[`Concise.TraceProjectors.projector_pair_trace, `Concise.TraceProjectors.centered_pair_trace, `Concise.TraceProjectors.rankOne_mul, `Concise.TraceProjectors.rankOne_trace, `Concise.QuadranceSpread.pair_product, `Matrix.trace_vecMulVec], #[`sorryAx]),
(`Concise.TraceProjectors.triangle_projector_trace, #[`Concise.TraceProjectors.rankOne_mul, `Concise.TraceProjectors.rankOne_trace, `Concise.HermitianCycles.omega, `Drk.FPL.KernelTriplePhase.normalizedTriple, `Matrix.trace_vecMulVec], #[`sorryAx]),
(`Concise.GenericTraceProjectors.projector_descent, #[`Concise.GenericTraceProjectors.projector_of_same_ray, `Concise.GenericTraceProjectors.projector_idempotent, `Concise.GenericTraceProjectors.projector_trace, `Concise.GenericTraceProjectors.centered_trace, `Concise.GenericTraceProjectors.projector_selfAdjoint, `Concise.GenericTraceProjectors.centered_selfAdjoint, `Concise.GenericTraceProjectors.imaginary_centered_specialUnitary, `LinearMap.trace_smulRight, `Projectivization.mk_eq_mk_iff], #[`Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree, `sorryAx]),
(`Concise.GenericTraceProjectors.pair_modulus_as_projector_trace, #[`Concise.GenericTraceProjectors.projector_pair_trace, `Concise.GenericTraceProjectors.centered_pair_trace, `Concise.GenericTraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.rankOne_trace, `LinearMap.trace_smulRight, `Concise.ArbitraryHermitianGeometry.pairModulus], #[`Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree, `sorryAx]),
(`Concise.GenericTraceProjectors.projector_form_scale, #[`Concise.GenericTraceProjectors.projector_action], #[`Concise.TraceProjectors.projector, `Concise.HermitianCycles.signedHermitian, `Concise.ArbitraryHermitianGeometry.gram, `Concise.ArbitraryHermitianGeometry.basisThree, `sorryAx]),
(`Concise.GenericTraceProjectors.signed_matrix_projector, #[`Concise.GenericTraceProjectors.signedForm_apply, `Concise.GenericTraceProjectors.projector_action, `Concise.TraceProjectors.projector_action, `Matrix.toLin'_apply], #[`sorryAx]),
(`Concise.GenericTraceProjectors.signed_matrix_centered, #[`Concise.GenericTraceProjectors.signed_matrix_projector, `Concise.GenericTraceProjectors.centered, `Concise.TraceProjectors.centered], #[`sorryAx]),
(`Concise.ClosedProjectorCycles.reverseProduct_rankOne, #[`Concise.ClosedProjectorCycles.reverseProduct_succ, `Concise.ClosedProjectorCycles.openEdges_succ, `Concise.ClosedProjectorCycles.diagonals_succ, `Concise.GenericTraceProjectors.rankOne_mul, `Concise.GenericTraceProjectors.projector], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace]),
(`Concise.ClosedProjectorCycles.closedCycle_eq_close, #[`finRotate_of_lt, `finRotate_last, `Fin.prod_univ_castSucc, `Finset.prod_div_distrib], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace]),
(`Concise.ClosedProjectorCycles.trace_reverseProduct, #[`Concise.ClosedProjectorCycles.reverseProduct_rankOne, `Concise.ClosedProjectorCycles.closedCycle_eq_close, `Concise.GenericTraceProjectors.rankOne_trace, `LinearMap.trace_smulRight], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace]),
(`Concise.ClosedProjectorCycles.closed_cycle_projector_trace, #[`Concise.ClosedProjectorCycles.trace_reverseProduct], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace]),
(`Concise.ClosedProjectorCycles.reverseMatrixProduct_toLin, #[`Concise.GenericTraceProjectors.signed_matrix_projector, `map_list_prod], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace]),
(`Concise.ClosedProjectorCycles.matrix_cycle_trace, #[`Concise.ClosedProjectorCycles.closed_cycle_projector_trace, `Concise.ClosedProjectorCycles.reverseMatrixProduct_toLin, `Concise.ClosedProjectorCycles.actual_cycle_eq_generic, `Matrix.trace_toLin'_eq], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace]),
(`Concise.ClosedProjectorCycles.affine_closed_cycle_projector_trace, #[`Concise.ClosedProjectorCycles.matrix_cycle_trace, `Concise.ClosedCycles.closedCycle_affine, `Concise.ClosedCycles.ClosedCycleDomain], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace]),
(`Concise.ClosedProjectorCycles.reverseProduct_form_scale, #[`Concise.GenericTraceProjectors.projector_form_scale], #[`sorryAx, `Concise.TraceProjectors.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectors.projector_pair_trace])]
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
  IO.FS.writeFile "/private/tmp/CH2ProjectorIntegration/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let modules := #[`Concise.TraceProjectors,`Concise.GenericTraceProjectors,`Concise.ClosedProjectorCycles]
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorIntegration/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end ProjectorIntegrationAudit
#check Concise.TraceProjectors.Operator
#check Concise.TraceProjectors.dualRow
#check Concise.TraceProjectors.rankOne
#check Concise.TraceProjectors.projector
#check Concise.TraceProjectors.centered
#check Concise.TraceProjectors.SelfAdjoint
#check Concise.TraceProjectors.SpecialUnitaryCondition
#check Concise.TraceProjectors.dualRow_dot
#check Concise.TraceProjectors.dot_dualRow
#check Concise.TraceProjectors.rankOne_action
#check Concise.TraceProjectors.rankOne_trace
#check Concise.TraceProjectors.rankOne_mul
#check Concise.TraceProjectors.projector_action
#check Concise.TraceProjectors.projector_discarded
#check Concise.TraceProjectors.projector_idempotent
#check Concise.TraceProjectors.projector_trace
#check Concise.TraceProjectors.centered_trace
#check Concise.TraceProjectors.projector_scale
#check Concise.TraceProjectors.projector_selfAdjoint
#check Concise.TraceProjectors.centered_selfAdjoint
#check Concise.TraceProjectors.imaginary_centered_specialUnitary
#check Concise.TraceProjectors.projector_pair_trace
#check Concise.TraceProjectors.centered_pair_trace
#check Concise.TraceProjectors.nonisotropic_ne_zero
#check Concise.TraceProjectors.projector_of_same_ray
#check Concise.TraceProjectors.projector_descent
#check Concise.TraceProjectors.pair_modulus_as_projector_trace
#check Concise.TraceProjectors.triangle_projector_trace
#check Concise.GenericTraceProjectors.functional
#check Concise.GenericTraceProjectors.rankOne
#check Concise.GenericTraceProjectors.projector
#check Concise.GenericTraceProjectors.centered
#check Concise.GenericTraceProjectors.SelfAdjoint
#check Concise.GenericTraceProjectors.SpecialUnitaryCondition
#check Concise.GenericTraceProjectors.rankOne_action
#check Concise.GenericTraceProjectors.projector_action
#check Concise.GenericTraceProjectors.rankOne_mul
#check Concise.GenericTraceProjectors.projector_idempotent
#check Concise.GenericTraceProjectors.projector_scale
#check Concise.GenericTraceProjectors.projector_form_scale
#check Concise.GenericTraceProjectors.nonisotropic_ne_zero
#check Concise.GenericTraceProjectors.projector_of_same_ray
#check Concise.GenericTraceProjectors.projector_selfAdjoint
#check Concise.GenericTraceProjectors.centered_selfAdjoint
#check Concise.GenericTraceProjectors.rankOne_trace
#check Concise.GenericTraceProjectors.projector_trace
#check Concise.GenericTraceProjectors.centered_trace
#check Concise.GenericTraceProjectors.imaginary_centered_specialUnitary
#check Concise.GenericTraceProjectors.projector_pair_trace
#check Concise.GenericTraceProjectors.centered_pair_trace
#check Concise.GenericTraceProjectors.projector_descent
#check Concise.GenericTraceProjectors.pair_modulus_as_projector_trace
#check Concise.GenericTraceProjectors.signedForm
#check Concise.GenericTraceProjectors.signedForm_apply
#check Concise.GenericTraceProjectors.signedForm_hermitian
#check Concise.GenericTraceProjectors.signed_matrix_projector
#check Concise.GenericTraceProjectors.signed_matrix_centered
#check Concise.ClosedProjectorCycles.reverseProduct
#check Concise.ClosedProjectorCycles.openEdges
#check Concise.ClosedProjectorCycles.diagonals
#check Concise.ClosedProjectorCycles.closedCycle
#check Concise.ClosedProjectorCycles.reverseProduct_succ
#check Concise.ClosedProjectorCycles.openEdges_succ
#check Concise.ClosedProjectorCycles.diagonals_succ
#check Concise.ClosedProjectorCycles.reverseProduct_rankOne
#check Concise.ClosedProjectorCycles.closedCycle_eq_close
#check Concise.ClosedProjectorCycles.closedCycle_form_scale
#check Concise.ClosedProjectorCycles.reverseProduct_form_scale
#check Concise.ClosedProjectorCycles.trace_reverseProduct
#check Concise.ClosedProjectorCycles.closed_cycle_projector_trace
#check Concise.ClosedProjectorCycles.reverseMatrixProduct
#check Concise.ClosedProjectorCycles.reverseMatrixProduct_toLin
#check Concise.ClosedProjectorCycles.actual_cycle_eq_generic
#check Concise.ClosedProjectorCycles.matrix_cycle_trace
#check Concise.ClosedProjectorCycles.affine_closed_cycle_projector_trace
