import Lean
import Concise.ClosedProjectorCyclesDraft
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
  let checks : Array (Name × Array Name × Array Name) := #[(`Concise.ClosedProjectorCyclesDraft.reverseProduct_rankOne, #[`Concise.ClosedProjectorCyclesDraft.reverseProduct_succ, `Concise.ClosedProjectorCyclesDraft.openEdges_succ, `Concise.ClosedProjectorCyclesDraft.diagonals_succ, `Concise.GenericTraceProjectorDraft.rankOne_mul, `Concise.GenericTraceProjectorDraft.projector], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace]),
(`Concise.ClosedProjectorCyclesDraft.closedCycle_eq_close, #[`finRotate_of_lt, `finRotate_last, `Fin.prod_univ_castSucc, `Finset.prod_div_distrib], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace]),
(`Concise.ClosedProjectorCyclesDraft.trace_reverseProduct, #[`Concise.ClosedProjectorCyclesDraft.reverseProduct_rankOne, `Concise.ClosedProjectorCyclesDraft.closedCycle_eq_close, `Concise.GenericTraceProjectorDraft.rankOne_trace, `LinearMap.trace_smulRight], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace]),
(`Concise.ClosedProjectorCyclesDraft.closed_cycle_projector_trace, #[`Concise.ClosedProjectorCyclesDraft.trace_reverseProduct], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace]),
(`Concise.ClosedProjectorCyclesDraft.reverseMatrixProduct_toLin, #[`Concise.GenericTraceProjectorDraft.signed_matrix_projector, `map_list_prod], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace]),
(`Concise.ClosedProjectorCyclesDraft.matrix_cycle_trace, #[`Concise.ClosedProjectorCyclesDraft.closed_cycle_projector_trace, `Concise.ClosedProjectorCyclesDraft.reverseMatrixProduct_toLin, `Concise.ClosedProjectorCyclesDraft.actual_cycle_eq_generic, `Matrix.trace_toLin'_eq], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace]),
(`Concise.ClosedProjectorCyclesDraft.affine_closed_cycle_projector_trace, #[`Concise.ClosedProjectorCyclesDraft.matrix_cycle_trace, `Concise.ClosedCycles.closedCycle_affine, `Concise.ClosedCycles.ClosedCycleDomain], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace]),
(`Concise.ClosedProjectorCyclesDraft.reverseProduct_form_scale, #[`Concise.GenericTraceProjectorDraft.projector_form_scale], #[`sorryAx, `Concise.TraceProjectorDraft.triangle_projector_trace, `Concise.ClosedCycles.first_cycle_triangle, `Concise.ClosedCycles.first_cycle_pair, `Concise.GenericTraceProjectorDraft.projector_pair_trace])]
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
  IO.FS.writeFile "/private/tmp/CH2ClosedProjectorCycles/routes.json" (Json.arr rows).pretty
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let owner := env.header.moduleNames[idx]!
    unless owner == `Concise.ClosedProjectorCyclesDraft do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ClosedProjectorCycles/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"Audited {rows.size} owned declarations"
end TraceAudit
#check Concise.ClosedProjectorCyclesDraft.reverseProduct
#check Concise.ClosedProjectorCyclesDraft.openEdges
#check Concise.ClosedProjectorCyclesDraft.diagonals
#check Concise.ClosedProjectorCyclesDraft.closedCycle
#check Concise.ClosedProjectorCyclesDraft.reverseProduct_succ
#check Concise.ClosedProjectorCyclesDraft.openEdges_succ
#check Concise.ClosedProjectorCyclesDraft.diagonals_succ
#check Concise.ClosedProjectorCyclesDraft.reverseProduct_rankOne
#check Concise.ClosedProjectorCyclesDraft.closedCycle_eq_close
#check Concise.ClosedProjectorCyclesDraft.closedCycle_form_scale
#check Concise.ClosedProjectorCyclesDraft.reverseProduct_form_scale
#check Concise.ClosedProjectorCyclesDraft.trace_reverseProduct
#check Concise.ClosedProjectorCyclesDraft.closed_cycle_projector_trace
#check Concise.ClosedProjectorCyclesDraft.reverseMatrixProduct
#check Concise.ClosedProjectorCyclesDraft.reverseMatrixProduct_toLin
#check Concise.ClosedProjectorCyclesDraft.actual_cycle_eq_generic
#check Concise.ClosedProjectorCyclesDraft.matrix_cycle_trace
#check Concise.ClosedProjectorCyclesDraft.affine_closed_cycle_projector_trace
