import Lean
import CH2PositiveCone
set_option maxHeartbeats 0
open Lean Elab Command
namespace PositiveConeAudit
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
    unless env.header.moduleNames[idx]! == `CH2PositiveCone do continue
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom: {n}: {a}"
    rows := rows.push (Json.mkObj [("name",toJson n.toString), ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")), ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2PositiveConeAudit/owned-axioms.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} compiled owned declarations audited"
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``Concise.PositiveConeDraft.orthogonal_energy_neg, #[``Concise.PositiveConeDraft.tail_cauchy, ``Concise.PositiveConeDraft.orthogonal_time_bound]),
    (``Concise.PositiveConeDraft.reverse_cauchy, #[``Concise.PositiveConeDraft.orthogonal_energy_nonpos, ``Concise.QuadranceSpread.projected_norm, ``Concise.QuadranceSpread.projection_incident]),
    (``Concise.PositiveConeDraft.realPair_eq_one_iff_proportional, #[``Concise.PositiveConeDraft.orthogonal_energy_eq_zero, ``Concise.PositiveConeDraft.projected_energy])]
  let mut rows : Array Json := #[]
  for (root, required) in checks do
    let reached := reachable env root
    for n in required do
      unless reached.contains n do throwError "Missing {root} -> {n}"
    for n in #[`Drk.FPL.KernelGeometryCover.MetricFromKernel, `Drk.FPL.KernelGeometryCover.CH2Distance, `Drk.FPL.KernelGeometryCover.CH2MetricReadout] do
      if reached.contains n then throwError "Forbidden {root} -> {n}"
    rows := rows.push (Json.mkObj [("root",toJson root.toString),("required",toJson (required.map Name.toString)),("dependency_count",toJson reached.size)])
  IO.FS.writeFile "/private/tmp/CH2PositiveConeAudit/routes.json" (Json.arr rows).pretty
  logInfo m!"All {rows.size} actual-dependency routes passed"
end PositiveConeAudit
#check @Concise.PositiveConeDraft.tailPair_eq_inner
#check @Concise.PositiveConeDraft.tailEnergy_eq_norm_sq
#check @Concise.PositiveConeDraft.tailEnergy_nonneg
#check @Concise.PositiveConeDraft.diagonal_eq_energy
#check @Concise.PositiveConeDraft.positive_iff
#check @Concise.PositiveConeDraft.positive_time_ne_zero
#check @Concise.PositiveConeDraft.positive_diagonal_ne_zero
#check @Concise.PositiveConeDraft.tail_cauchy
#check @Concise.PositiveConeDraft.orthogonal_time_bound
#check @Concise.PositiveConeDraft.orthogonal_energy_nonpos
#check @Concise.PositiveConeDraft.orthogonal_energy_eq_zero
#check @Concise.PositiveConeDraft.orthogonal_energy_neg
#check @Concise.PositiveConeDraft.projected_energy
#check @Concise.PositiveConeDraft.reverse_cauchy
#check @Concise.PositiveConeDraft.reverse_cauchy_eq_iff_projected_zero
#check @Concise.PositiveConeDraft.reverse_cauchy_eq_iff_proportional
#check @Concise.PositiveConeDraft.positive_affineLift_iff
#check @Concise.PositiveConeDraft.pairEta_eq_realPair
#check @Concise.PositiveConeDraft.realPair_ge_one
#check @Concise.PositiveConeDraft.realPair_eq_one_iff_proportional
