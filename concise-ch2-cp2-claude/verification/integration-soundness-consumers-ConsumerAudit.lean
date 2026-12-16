import Lean
import Concise
import Concise.ConstructiveCertifiedSoundness
set_option maxHeartbeats 0
open Lean Elab Command
namespace SoundnessConsumerReview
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

def reachable (env : Environment) (root : Name) : NameHashSet × NameMap Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut parent : NameMap Name := {}
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    seen := seen.insert name
    for child in direct env name do
      unless parent.contains child || child == root do parent := parent.insert child name
      pending := pending.push child
  return (seen, parent)

def path (parents : NameMap Name) (root target : Name) : Array String := Id.run do
  let mut result := [target.toString]
  let mut current := target
  let mut fuel := parents.size + 1
  while current != root && fuel > 0 do
    fuel := fuel - 1
    match parents.find? current with
    | none => break
    | some p => current := p; result := p.toString :: result
  return result.toArray

run_cmd do
  let env ← getEnv
  let encoded := `Concise.ConstructiveCertifiedSoundness.encoded_sound
  let legacy := `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound
  let oldSound := #[`Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number,
    `Drk.Logicality.NativeArithmetic.inferTraceProof_sound_number,
    `Drk.Logicality.NativeArithmetic.checkTraceProof_sound_number,
    `Drk.Logicality.NativeArithmetic.inferNProof_sound_number,
    `Drk.Logicality.NativeArithmetic.inferAProof_sound_number]
  let mut bridgeRows : Array Json := #[]
  let mut failed := false
  for n in #[encoded, legacy] do
    let axs ← collectAxioms n
    let expected := if n == encoded then #[``propext, ``Quot.sound]
      else #[``propext, ``Quot.sound, ``Classical.choice]
    unless axs.size == expected.size && expected.all axs.contains do
      failed := true
      logError m!"Unexpected bridge axioms {n}: {axs}"
    let (seen, parents) := reachable env n
    let required := #[`Concise.ConstructiveSoundness.raw_sound,
      `Concise.ConstructiveRoundtrip.decodeNFormula_encode]
    for k in required do
      unless seen.contains k do failed := true; logError m!"Missing {n} -> {k}"
    for k in oldSound do
      if seen.contains k then failed := true; logError m!"Old semantic proof {n} -> {k}"
    let extra := if n == encoded then #[legacy,
      `Concise.ConstructiveCodecs.checkTraceProofCode_eq,
      `Concise.ConstructiveCodecs.decodeNFormula_eq,
      `Drk.Logicality.NativeArithmetic.decode_encodeNFormula] else #[]
    for k in extra do
      if seen.contains k then failed := true; logError m!"Unexpected compatibility {n} -> {k}"
    if n == legacy && !seen.contains `Concise.ConstructiveCodecs.checkTraceProofCode_eq then
      failed := true; logError m!"Missing actual old/new checker conversion"
    bridgeRows := bridgeRows.push (Json.mkObj [("name",toJson n.toString),
      ("axioms",toJson (axs.map Name.toString)),("expected_axioms",toJson (expected.map Name.toString)),
      ("required",toJson (required.map Name.toString)),
      ("forbidden",toJson ((oldSound ++ extra).map Name.toString)),
      ("reachable_count",toJson seen.size),
      ("axiom_paths",Json.arr (axs.map fun a => Json.mkObj [("axiom",toJson a.toString),
        ("path",toJson (path parents n a))]))])
  IO.FS.writeFile "/private/tmp/CH2SoundnessConsumersReview/bridge-audit.json" (Json.arr bridgeRows).pretty
  let checks : Array (Name × Name) := #[
(`Concise.CompatibleCertificate.geometric_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.CubicCertificate.certified_coefficients, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.CubicSolution.permutation_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.FieldIncidenceSolution.joint_formulas_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.IncidenceSolution.joint_formulas_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.PowerCertificateSemantics.formula_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.ProductSolution.product_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.ProductSolution.joint_formulas_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.ProjectionSolution.formula_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.ProjectorCertificateSemantics.formula_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.SignedIncidenceSolution.joint_formulas_of_accepted, `Concise.ConstructiveCertifiedSoundness.legacy_checked_sound),
(`Concise.SolutionMembership.proofMember_sound, `Concise.ConstructiveCertifiedSoundness.encoded_sound)]
  let mut rows : Array Json := #[]
  for (root, bridge) in checks do
    let some info := env.checked.get.find? root | throwError "Missing consumer {root}"
    let value := match info with
      | .thmInfo v => v.value
      | _ => panic! "Consumer is not a theorem"
    let directBody := value.getUsedConstants
    unless directBody.contains bridge do failed := true; logError m!"No direct call {root} -> {bridge}"
    let (seen, parents) := reachable env root
    let required := #[bridge, encoded, `Concise.ConstructiveSoundness.raw_sound,
      `Concise.ConstructiveRoundtrip.decodeNFormula_encode]
    for k in required do
      unless seen.contains k do failed := true; logError m!"Missing {root} -> {k}"
    let extra := if root == `Concise.SolutionMembership.proofMember_sound then
      #[legacy, `Concise.SolutionMembership.proofMember_checked,
        `Concise.SolutionMembership.proofMember_legacy_iff,
        `Concise.ConstructiveCodecs.checkTraceProofCode_eq] else #[]
    let forbidden := oldSound ++ extra
    let violations := forbidden.filter seen.contains
    if !violations.isEmpty then
      failed := true
      logError m!"Forbidden consumer path {root}: {violations}"
    let axs ← collectAxioms root
    rows := rows.push (Json.mkObj [("root",toJson root.toString),
      ("direct_bridge",toJson bridge.toString),("direct_bridge_present",toJson (directBody.contains bridge)),
      ("required",toJson (required.map Name.toString)),("forbidden",toJson (forbidden.map Name.toString)),
      ("violations",toJson (violations.map Name.toString)),
      ("violation_paths",Json.arr (violations.map fun n => Json.mkObj [("target",toJson n.toString),
        ("path",toJson (path parents root n))])),
      ("axioms",toJson (axs.map Name.toString)),("reachable_count",toJson seen.size)])
  IO.FS.writeFile "/private/tmp/CH2SoundnessConsumersReview/consumer-routes.json" (Json.arr rows).pretty
  unless rows.size == 12 do throwError "Wrong consumer count {rows.size}"
  if failed then throwError "Soundness consumer review failed; see JSON diagnostics"
  logInfo m!"Checked both bridge axiom sets, all 12 direct consumer calls and required/forbidden closures"
end SoundnessConsumerReview
