import Lean
import CH2BallEstimate
set_option maxHeartbeats 0
open Lean Elab Command
namespace BallEstimateAudit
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
  let mut rows : Array Json := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless env.header.moduleNames[idx]! == `CH2BallEstimate do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom: {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString), ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")), ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2PositiveConeAudit/ball-owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} compiled owned declarations audited"
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``Concise.BallEstimateDraft.coordinateGap_le_pair_sub_one, #[``Concise.BallEstimateDraft.affine_pair_remainder, ``Concise.PositiveConeDraft.positive_affineLift_iff]),
    (``Concise.BallEstimateDraft.coordinate_norm_le_sinh_distance, #[``Concise.BallEstimateDraft.coordinateGap_le_pair_sub_one, ``Concise.BallEstimateDraft.coordinate_norm_le_sqrt_gap, ``Concise.PositiveRayMetricDraft.affine_cosh_readout, ``Concise.PositiveRayMetricDraft.distance_nonneg])]
  let mut rows : Array Json := #[]
  for (root, required) in checks do
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in #[`Drk.FPL.KernelGeometryCover.MetricFromKernel, `Drk.FPL.KernelGeometryCover.CH2Distance, `Drk.FPL.KernelGeometryCover.CH2MetricReadout] do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),("dependency_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2PositiveConeAudit/ball-routes.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} actual-dependency routes passed"
end BallEstimateAudit
#check @Concise.BallEstimateDraft.coordinateGap
#check @Concise.BallEstimateDraft.affine_pair_remainder
#check @Concise.BallEstimateDraft.affine_energy_le_one
#check @Concise.BallEstimateDraft.coordinateGap_nonneg
#check @Concise.BallEstimateDraft.coordinateGap_le_pair_sub_one
#check @Concise.BallEstimateDraft.coordinate_norm_le_sqrt_gap
#check @Concise.BallEstimateDraft.coordinate_norm_le_sinh_distance
