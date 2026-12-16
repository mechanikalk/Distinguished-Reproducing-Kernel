import Lean
import CH2HyperbolicMetric
set_option maxHeartbeats 0
set_option pp.universes true
#check @Concise.HyperbolicMetricDraft.orthogonal_cauchy
#check @Concise.HyperbolicMetricDraft.unit_overlap_bound
#check @Concise.HyperbolicMetricDraft.realPair_rescaling
#check @Concise.HyperbolicMetricDraft.normalize_energy
#check @Concise.HyperbolicMetricDraft.vectorDistance_triangle
#print axioms Concise.HyperbolicMetricDraft.energy_zero
#print axioms Concise.HyperbolicMetricDraft.positive_nonzero
#print axioms Concise.HyperbolicMetricDraft.energy_smul
#print axioms Concise.HyperbolicMetricDraft.positive_smul
#print axioms Concise.HyperbolicMetricDraft.projected_energy_nonnull
#print axioms Concise.HyperbolicMetricDraft.projected_orthogonal
#print axioms Concise.HyperbolicMetricDraft.orthogonal_cauchy
#print axioms Concise.HyperbolicMetricDraft.unit_mixed_projection
#print axioms Concise.HyperbolicMetricDraft.norm_pair_comm
#print axioms Concise.HyperbolicMetricDraft.unit_pair_ge_one
#print axioms Concise.HyperbolicMetricDraft.unit_overlap_bound
#print axioms Concise.HyperbolicMetricDraft.realPair_rescaling
#print axioms Concise.HyperbolicMetricDraft.normalize
#print axioms Concise.HyperbolicMetricDraft.normalize_energy
#print axioms Concise.HyperbolicMetricDraft.normalize_scale_ne_zero
#print axioms Concise.HyperbolicMetricDraft.pairArg
#print axioms Concise.HyperbolicMetricDraft.unit_pairArg
#print axioms Concise.HyperbolicMetricDraft.normalize_pairArg
#print axioms Concise.HyperbolicMetricDraft.pairArg_ge_one
#print axioms Concise.HyperbolicMetricDraft.vectorDistance
#print axioms Concise.HyperbolicMetricDraft.vectorDistance_triangle

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localModule (n : Name) :=
    n.toString.startsWith "CH2" || n.toString.startsWith "Concise." ||
    n.toString.startsWith "Drk."
  let mut rows : Array Json := #[]
  let mut owned : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[idx]!
    unless localModule moduleName do continue
    let isOwned := moduleName.toString == "CH2HyperbolicMetric"
    if isOwned then owned := owned + 1
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quotient"
    let body := info.value? (allowOpaque := true)
    let bodyRefs := match body with
      | some v => v.getUsedConstants.map Name.toString
      | none => #[]
    let axioms ← if isOwned then collectAxioms name else pure #[]
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson moduleName.toString),
      ("kind", toJson kind), ("owned", toJson isOwned),
      ("type_references", toJson (info.type.getUsedConstants.map Name.toString)),
      ("body_references", toJson bodyRefs),
      ("axioms_audited", toJson isOwned), ("axioms", toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2HyperbolicMetric.dependencies.json" (Json.pretty (toJson rows))
  logInfo m!"Exported {rows.size} local declaration rows; all {owned} module-owned declarations axiom audited"
