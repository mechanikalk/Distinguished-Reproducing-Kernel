import Lean
import Concise
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace LowerValidityProbe
open Lean
structure Node where
  dependencies : Array Name
  isAxiom : Bool
  kind : String

def direct (env : Environment) (name : Name) : Node :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => ⟨v.type.getUsedConstants, true, "axiom"⟩
  | some (.defnInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "definition"⟩
  | some (.thmInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "theorem"⟩
  | some (.opaqueInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, false, "opaque"⟩
  | some (.quotInfo _) => ⟨#[], false, "quotient"⟩
  | some (.ctorInfo v) => ⟨v.type.getUsedConstants, false, "constructor"⟩
  | some (.recInfo v) => ⟨v.type.getUsedConstants, false, "recursor"⟩
  | some (.inductInfo v) => ⟨v.type.getUsedConstants ++ v.ctors.toArray, false, "inductive"⟩
  | none => ⟨#[], false, "missing"⟩

structure Graph where
  nodes : NameMap Node := {}
  reverse : NameMap (Array Name) := {}
  names : Array Name := #[]
  axioms : Array Name := #[]
  edgeCount : Nat := 0

def buildGraph (env : Environment) (roots : Array Name) : Graph := Id.run do
  let mut graph : Graph := {}
  let mut pending := roots
  let mut cursor := 0
  while cursor < pending.size do
    let name := pending[cursor]!
    cursor := cursor + 1
    if graph.nodes.contains name then continue
    let node := direct env name
    graph := { graph with
      nodes := graph.nodes.insert name node
      names := graph.names.push name
      axioms := if node.isAxiom then graph.axioms.push name else graph.axioms
      edgeCount := graph.edgeCount + node.dependencies.size }
    for dependency in node.dependencies do
      let parents := (graph.reverse.find? dependency).getD #[]
      graph := { graph with reverse := graph.reverse.insert dependency (parents.push name) }
      pending := pending.push dependency
  return graph

def collectAll (graph : Graph) : NameMap (Array Name) := Id.run do
  let mut results : NameMap (Array Name) := {}
  for axiomName in graph.axioms do
    let mut visited : NameHashSet := {}
    let mut pending := #[axiomName]
    let mut cursor := 0
    while cursor < pending.size do
      let name := pending[cursor]!
      cursor := cursor + 1
      if visited.contains name then continue
      visited := visited.insert name
      let previous := (results.find? name).getD #[]
      results := results.insert name (previous.push axiomName)
      pending := pending ++ (graph.reverse.find? name).getD #[]
  return results

def sorted (results : NameMap (Array Name)) (name : Name) : Array Name :=
  ((results.find? name).getD #[]).qsort Name.lt

def reachable (graph : Graph) (root : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut result : Array Name := #[]
  let mut pending := #[root]
  let mut cursor := 0
  while cursor < pending.size do
    let n := pending[cursor]!
    cursor := cursor + 1
    if seen.contains n then continue
    seen := seen.insert n
    result := result.push n
    pending := pending ++ ((graph.nodes.find? n).getD ⟨#[],false,"missing"⟩).dependencies
  return result


def roots : Array Name := #[`Concise.ProjectiveArithmetic.arithmetic_valid,`Concise.CarriedArithmetic.state_add_model,`Concise.CarriedArithmetic.state_mul_model,`Concise.CarriedArithmetic.state_neg_model,`Concise.CarriedArithmetic.state_sub_model,`Concise.CarriedArithmetic.state_arithmetic_valid,`Concise.CarriedInterpretation.add_comparison,`Concise.CarriedInterpretation.mul_comparison,`Concise.CarriedInterpretation.representativeAdd,`Concise.CarriedInterpretation.representativeMul,`Concise.CarriedInterpretation.add,`Concise.CarriedInterpretation.mul,`Concise.PowerCertificateSemantics.power_data,`Concise.PowerCertificateSemantics.representativePower,`Concise.PowerCertificateSemantics.representativePower_data,`Concise.PowerCertificateSolution.pointPower,`Concise.PowerCertificateSolution.representativePower_classOf,`Concise.PowerCertificateSolution.checked_pointPower,`Concise.PowerCertificateSolution.power_member_data]
def forbidden : Array Name := #[`Concise.ProjectiveArithmetic.add_valid,`Concise.ProjectiveArithmetic.neg_valid,`Concise.ProjectiveArithmetic.sub_valid,`Concise.ProjectiveArithmetic.mul_valid,`Concise.ProjectiveReciprocal.reciprocal_valid,`Concise.ProjectiveReciprocal.division_valid]
def fixed : Array Name := #[`Concise.IncidenceCertificateCore.additionCertificate,`Concise.IncidenceCertificateCore.addition_accepted,`Concise.IncidenceCertificateCore.multiplicationCertificate,`Concise.IncidenceCertificateCore.multiplication_accepted,`Concise.IncidenceNegSubCore.negationCertificate,`Concise.IncidenceNegSubCore.negation_accepted,`Concise.IncidenceNegSubCore.subtractionCertificate,`Concise.IncidenceNegSubCore.subtraction_accepted]
end LowerValidityProbe

open Lean Elab Command LowerValidityProbe in
run_cmd do
  let env ← getEnv
  for root in roots do
    unless env.contains root do throwError "Missing root {root}"
  let graph := buildGraph env roots
  let memo := collectAll graph
  let mut rows : Array Json := #[]
  for root in roots do
    let closure := reachable graph root
    let reached := forbidden.filter closure.contains
    unless reached.isEmpty do throwError "Old recipe validators remain at {root}: {reached}"
    let builtin := (← collectAxioms root).qsort Name.lt
    unless builtin == sorted memo root do throwError "Axiom collector mismatch {root}"
    for ax in builtin do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do throwError "Unexpected axiom {root}: {ax}"
    let generic := closure.contains `Concise.IncidenceValidity.valid_of_nonzero
    unless root == `Concise.PowerCertificateSemantics.power_data || generic do
      throwError "New generic proof absent at {root}"
    rows := rows.push <| Json.mkObj [("root",toJson root.toString),("old_six_validators_reached",toJson (reached.map Name.toString)),("generic_validity_reached",toJson generic),("builtin_axioms",toJson (builtin.map Name.toString)),("builtin_memo_equal",toJson true),("retained_fixed_coefficient_suppliers",toJson ((fixed.filter closure.contains).map Name.toString)),("full_imported_closure_count",toJson closure.size)]
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-construction-validity/next-lower-validity/proof-route-probe.json" (Json.pretty <| Json.mkObj [("status",toJson "passed-private-exploratory-routes"),("root_count",toJson roots.size),("rows",Json.arr rows),("scope",toJson "Nineteen selected full imported proof/data routes only, including the two formerly blocked power-data interfaces. No whole-environment preservation or global elimination claim; fixed coefficient proof suppliers remain explicit.")])
  logInfo m!"All {roots.size} selected lower-validity routes avoid old six recipe validators"
