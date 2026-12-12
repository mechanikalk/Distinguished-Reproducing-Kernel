import PhasePairingMember
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace PhasePairingMemberAudit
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


end PhasePairingMemberAudit

open Lean Elab Command PhasePairingMemberAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-kernel-pairing/phase-member"
  let env ← getEnv
  let names := (env.constants.toList.filterMap fun (n, _) => do
    let idx ← env.getModuleIdxFor? n
    if env.header.moduleNames[idx]! == `PhasePairingMember then some n else none).toArray.qsort Name.lt
  IO.FS.writeFile (directory / "compiled-inventory.json") (Json.pretty <| toJson (names.map Name.toString))
  unless names.size == 18 do throwError "Unexpected PhasePairingMember ownership census {names.size}"
  let ownedExpected := #[`Concise.PhasePairingMember.TableCompatible,
    `Concise.PhasePairingMember.compatible_iff_kernel_of_accepted,
    `Concise.PhasePairingMember.compatible_iff_kernel_of_member,
    `Concise.PhasePairingMember.normalized_exists_unique_of_accepted,
    `Concise.PhasePairingMember.normalized_exists_unique_of_member,
    `Concise.PhasePairingMember.normalized_hermitian_of_accepted,
    `Concise.PhasePairingMember.normalized_hermitian_of_member,
    `Concise.PhasePairingMember.normalized_pairing_of_member,
    `Concise.PhasePairingMember.pairing_classification_of_accepted,
    `Concise.PhasePairingMember.pairing_normalized_of_accepted,
    `Concise.PhasePairingMember.pairing_of_member,
    `Concise.PhasePairingMember.projection_exists_unique_of_accepted,
    `Concise.PhasePairingMember.projection_exists_unique_of_member,
    `Concise.PhasePairingMember.projector_of_accepted,
    `Concise.PhasePairingMember.projector_of_member,
    `Concise.PhasePairingMember.quadrance_spread_of_accepted,
    `Concise.PhasePairingMember.quadrance_spread_of_member,
    `Concise.PhasePairingMember.TableCompatible._proof_1]
  unless names == ownedExpected.qsort Name.lt do throwError "Owned declaration set changed"
  let supplements : Array Name := #[]
  let exclusions := #[`Concise.QuadranceSpread.projected, `Concise.QuadranceSpread.quadrance,
    `Concise.QuadranceSpread.pointLineSpread, `Concise.GenericTraceProjectors.projector,
    `Concise.CubicCertificate.certificate, `Concise.CubicCertificate.certificateCode,
    `Concise.CubicCertificate.certificate_infers, `Concise.CubicCertificate.certificate_accepted,
    `Concise.CubicCertificate.certificateCode_accepted, `Concise.CubicCertificate.solution_member,
    `Concise.CubicCertificate.coefficientCertificates,
    `Concise.CubicCertificate.coefficientCalculations_checked,
    `Concise.CompactCubicCore.multiplication_normalizes,
    `Concise.CompactCubicCore.coefficient_complete,
    `Concise.PolynomialSemanticsCore.cubic_certificate,
    `Concise.KernelFromCore.cube_as_table, `Concise.KernelFromCore.compact_kernel,
    `Concise.KernelFromCore.noncompact_kernel, `Concise.CubicBridge.actual_kernel_expansion,
    `Drk.FPL.CompactCubicSections.kernelSection_eq_synthesis, `sorryAx,
    `Concise.GenericTraceProjectors.functional, `Concise.GenericTraceProjectors.rankOne,
    `Concise.GenericTraceProjectors.centered,
    `Concise.PairingRecovery.compact_kernel_pairing_unique,
    `Concise.PairingRecovery.compact_kernel_pairing_exists_unique,
    `Concise.PairingRecovery.real_cube_injective,
    `Concise.NoncompactPairing.noncompact_kernel_pairing_unique,
    `Concise.NoncompactPairing.noncompact_kernel_pairing_exists_unique]
  for n in supplements do
    unless (env.checked.get.find? n).isSome do throwError "Unknown audit root {n}"
  IO.FS.writeFile (directory / "audit-name-checks.json") (Json.pretty <| Json.mkObj [
    ("supplement_roots", toJson (supplements.map Name.toString)),
    ("exclusions", toJson (exclusions.map Name.toString)),
    ("exclusions_present", toJson ((exclusions.filter fun n => (env.checked.get.find? n).isSome).map Name.toString)),
    ("exclusions_not_imported", toJson ((exclusions.filter fun n => !(env.checked.get.find? n).isSome).map Name.toString)),
    ("all_supplement_roots_present", toJson true)])
  let graph := buildGraph env (names ++ supplements)
  let memo := collectAll graph
  let mut graphRows : Array Json := #[]
  for n in graph.names do
    let node := (graph.nodes.find? n).getD ⟨#[],false,"missing"⟩
    let info := env.checked.get.find? n
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name",toJson n.toString),("kind",toJson node.kind),
      ("dependencies",toJson (node.dependencies.map Name.toString)),
      ("type_references",toJson (typeRefs.map Name.toString)),
      ("body_references",toJson (bodyRefs.map Name.toString))]
  IO.FS.writeFile (directory / "full-graph.json") (Json.arr graphRows).pretty
  let mut rows : Array Json := #[]
  for n in names do
    let axes := (← collectAxioms n).qsort Name.lt
    let cached := sorted memo n
    unless axes == cached do throwError "Builtin/memo mismatch {n}"
    unless axes.all (#[`propext, `Quot.sound, `Classical.choice].contains ·) do
      throwError "Unexpected axiom {n}: {axes}"
    rows := rows.push <| Json.mkObj [("name",toJson n.toString),
      ("kind",toJson (direct env n).kind),("builtin_axioms",toJson (axes.map Name.toString)),
      ("memoized_axioms",toJson (cached.map Name.toString)),("equal",toJson true)]
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status",toJson "passed"),("owned_count",toJson names.size),("rows",Json.arr rows),
    ("graph_nodes",toJson graph.names.size),("graph_edges",toJson graph.edgeCount)])
  logInfo m!"Audited {names.size} PhasePairingMember owners and exported {graph.names.size} full imported graph nodes"
