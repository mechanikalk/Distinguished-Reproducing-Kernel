import Concise
import Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NativeKernelCohortAudit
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



end NativeKernelCohortAudit
open Lean Elab Command NativeKernelCohortAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected Lean version"
  let env ← getEnv
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-kernel-return/canonical-audit-final"
  let modules : Array Name := #[`Concise.NativeEqualityCore, `Concise.NativeEqualitySemantics, `Concise.NativeEqualityProblemCore, `Concise.NativeEqualityProblemSemantics, `Concise.NativeKernelReturnCore, `Concise.NativeKernelReturnMeaning, `Concise.NativeKernelReturnProblemCore, `Concise.NativeKernelReturnProblemMeaning, `Concise.NativeFrameKernelCore, `Concise.NativeFrameKernelMeaning, `Concise.NativeEqualityCodecs, `Concise.NativeEqualityProblemInterpretation, `Concise.NativeEqualityProblemMembership, `Concise.NativeKernelReturnMembership, `Concise.NativeFrameKernelMembership]
  let coreModules : Array Name := #[`Concise.NativeEqualityCore, `Concise.NativeEqualityProblemCore, `Concise.NativeKernelReturnCore, `Concise.NativeKernelReturnProblemCore, `Concise.NativeFrameKernelCore, `Concise.NativeEqualityCodecs]
  let historicalModules : Array Name := #[`Drk.Papers.NoFreeParameters.CarriedAnchorFrame,
    `Drk.Papers.NoFreeParameters.CommutatorSelection,
    `Drk.Papers.NoFreeParameters.KernelJetCarrier,
    `Drk.Papers.NoFreeParameters.KernelJetGenerator,
    `Drk.Papers.NoFreeParameters.KernelSectionTransport,
    `Drk.Papers.NoFreeParameters.GlobalReturnSuccessor,
    `Drk.Papers.NoFreeParameters.IntrinsicPhaseSuccessor,
    `Drk.Papers.NoFreeParameters.ActualGeneratedCarrier,
    `Drk.Papers.NoFreeParameters.IntrinsicGeneratorRecursion,
    `Drk.Papers.NoFreeParameters.CompactCubicSections]
  let conciseModule (m : Name) := m.toString == "Concise" || m.toString.startsWith "Concise."
  let localModule (m : Name) := conciseModule m || m.toString == "Drk" || m.toString.startsWith "Drk."
  let mut allOwned : Array Json := #[]
  let mut localRows : Array Json := #[]
  let mut namespaceTheorems : Nat := 0
  let mut ownedTheorems : Nat := 0
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let moduleName := env.header.moduleNames[idx]!
    let k := (direct env n).kind
    if k == "theorem" && n.toString.startsWith "Concise." then namespaceTheorems := namespaceTheorems + 1
    if conciseModule moduleName then
      allOwned := allOwned.push <| Json.mkObj [("name",toJson n.toString),("module",toJson moduleName.toString),("kind",toJson k)]
      if k == "theorem" then ownedTheorems := ownedTheorems + 1
    unless localModule moduleName do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun dep => do
      let i ← env.getModuleIdxFor? dep
      if localModule env.header.moduleNames[i]! then some dep.toString else none
    let body := info.value? (allowOpaque := true)
    let bodyDeps := match body with | some e => deps e | none => #[]
    localRows := localRows.push <| Json.mkObj [("name",toJson n.toString),("module",toJson moduleName.toString),
      ("kind",toJson k),("body_available",toJson body.isSome),("type_references",toJson (deps info.type)),("body_references",toJson bodyDeps)]
  let mut owned : Array Name := #[]
  let mut inventory : Array Json := #[]
  let mut suppliers : Array Json := #[]
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx]!
    if modules.contains module then owned := owned.push name
    if historicalModules.contains module && (direct env name).kind == "theorem" then
      suppliers := suppliers.push <| Json.mkObj [("name", toJson name.toString),
        ("module", toJson module.toString), ("kind", toJson "theorem")]
  owned := owned.qsort Name.lt
  unless !owned.isEmpty do throwError "Empty native kernel inventory"
  for name in owned do
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    inventory := inventory.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx]!.toString), ("kind", toJson (direct env name).kind)]
  IO.FS.writeFile (directory / "compiled-inventory.json") (Json.arr inventory).pretty
  IO.FS.writeFile (directory / "historical-supplier-inventory.json") (Json.arr suppliers).pretty
  IO.FS.writeFile (directory / "imported-modules.json") (toJson (env.header.moduleNames.map Name.toString)).pretty
  IO.FS.writeFile (directory / "all-owned-inventory.json") (Json.arr allOwned).pretty
  IO.FS.writeFile (directory / "local-references-raw.json") (Json.arr localRows).pretty
  let conciseModules := env.header.moduleNames.filter conciseModule
  IO.FS.writeFile (directory / "census.json") (Json.pretty <| Json.mkObj [
    ("concise_modules",toJson conciseModules.size),("owned_declarations",toJson allOwned.size),
    ("owned_theorems",toJson ownedTheorems),("namespace_theorems",toJson namespaceTheorems),
    ("local_graph_rows",toJson localRows.size),("fresh_axiom_queries_planned",toJson owned.size),
    ("full_main_axiom_audit_claimed",toJson false)])
  unless conciseModules.size == 155 do throwError "Wrong module census {conciseModules.size}"
  let expected : Array (String × String × String) := #[("Concise.NativeEqualityCodecs.ProblemWire","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.checkCode","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.checkCode_decoded","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.checkCode_encoded","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.checkCode_problem","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.decodeProblem","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.decodeProblem_encode","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.decodeProof","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.decodeProof_encode","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.encodeProblem","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.encodeProblem_injective","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.encodeProof","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.encodeProof_injective","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.problemCodec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.problemFromWire","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.problemToWire","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.problemWireCodec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.problem_wire_roundtrip","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.proofCodec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofFromWire","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofPayloadCodec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofToWire","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proof_wire_roundtrip","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.termsFromWire","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.termsToWire","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.terms_wire_roundtrip","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCore.Proof","Concise.NativeEqualityCore","inductive"),
("Concise.NativeEqualityCore.binary","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.check","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.compact_kernel_congruence_accepted","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.cube","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.cubeProof","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.false_inverse_equation_rejected","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.infer","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.inverse_congruence_accepted","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.join","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.kernel","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.kernelProof","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.lookup","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.mismatched_transitivity_rejected","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.missing_premise_rejected","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.noncompact_kernel_congruence_accepted","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.singular_inverse_accepted","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.unary","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityProblemCore.Problem","Concise.NativeEqualityProblemCore","inductive"),
("Concise.NativeEqualityProblemCore.check","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemInterpretation.NativeMatrix","Concise.NativeEqualityProblemInterpretation","definition"),
("Concise.NativeEqualityProblemInterpretation.NativeProblem","Concise.NativeEqualityProblemInterpretation","definition"),
("Concise.NativeEqualityProblemInterpretation.matrix_meaning","Concise.NativeEqualityProblemInterpretation","theorem"),
("Concise.NativeEqualityProblemInterpretation.problem_meaning","Concise.NativeEqualityProblemInterpretation","theorem"),
("Concise.NativeEqualityProblemInterpretation.problem_packet_view","Concise.NativeEqualityProblemInterpretation","theorem"),
("Concise.NativeEqualityProblemMembership.Member","Concise.NativeEqualityProblemMembership","definition"),
("Concise.NativeEqualityProblemMembership.ReproductiveProblemHolds","Concise.NativeEqualityProblemMembership","definition"),
("Concise.NativeEqualityProblemMembership.StoredProblemHolds","Concise.NativeEqualityProblemMembership","definition"),
("Concise.NativeEqualityProblemMembership.accepted_sound","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_at","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_exists","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_exists_of_source","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_four_returns","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_history","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_iff","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_native","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_sound","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.member_source_sections","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.stored_of_accepted","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemMembership.stored_packet_iff","Concise.NativeEqualityProblemMembership","theorem"),
("Concise.NativeEqualityProblemSemantics.HoldsProblem","Concise.NativeEqualityProblemSemantics","definition"),
("Concise.NativeEqualityProblemSemantics.check_matrix_sound","Concise.NativeEqualityProblemSemantics","theorem"),
("Concise.NativeEqualityProblemSemantics.check_sound","Concise.NativeEqualityProblemSemantics","theorem"),
("Concise.NativeEqualityProblemSemantics.evalMatrix","Concise.NativeEqualityProblemSemantics","definition"),
("Concise.NativeEqualityProblemSemantics.evalProblem","Concise.NativeEqualityProblemSemantics","definition"),
("Concise.NativeEqualitySemantics.ResultHolds","Concise.NativeEqualitySemantics","definition"),
("Concise.NativeEqualitySemantics.binary_sound","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualitySemantics.check_sound","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualitySemantics.eval_cube","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualitySemantics.eval_kernel","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualitySemantics.infer_sound","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualitySemantics.join_sound","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualitySemantics.lookup_mem","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualitySemantics.unary_sound","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeFrameKernelCore.accepted","Concise.NativeFrameKernelCore","theorem"),
("Concise.NativeFrameKernelCore.certificate","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.missing_phase_premise_rejected","Concise.NativeFrameKernelCore","theorem"),
("Concise.NativeFrameKernelCore.mul0","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.mul1","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.multipliers","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.original","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.overlapProof","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.overlap_accepted","Concise.NativeFrameKernelCore","theorem"),
("Concise.NativeFrameKernelCore.pair00","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.pair01","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.pair10","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.pair11","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.phaseNorm","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.premises","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.problem","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.returned","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.trace","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.u00","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.u01","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.u10","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.u11","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.w0","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.w1","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.z0","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelCore.z1","Concise.NativeFrameKernelCore","definition"),
("Concise.NativeFrameKernelMeaning.FullStatement","Concise.NativeFrameKernelMeaning","definition"),
("Concise.NativeFrameKernelMeaning.allParameters_self","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.directionOf","Concise.NativeFrameKernelMeaning","definition"),
("Concise.NativeFrameKernelMeaning.eval_original","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.eval_returned","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.eval_u00","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.eval_u01","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.eval_u10","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.eval_u11","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.firstPoint","Concise.NativeFrameKernelMeaning","definition"),
("Concise.NativeFrameKernelMeaning.full_of_accepted","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.holds_iff_matrices","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.matrix_at_valuation_iff","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.matrix_realized","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.phase_unit_iff","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.premises_iff","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.problem_iff_full","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.returnMatrix","Concise.NativeFrameKernelMeaning","definition"),
("Concise.NativeFrameKernelMeaning.secondPoint","Concise.NativeFrameKernelMeaning","definition"),
("Concise.NativeFrameKernelMeaning.valuation","Concise.NativeFrameKernelMeaning","definition"),
("Concise.NativeFrameKernelMembership.code","Concise.NativeFrameKernelMembership","definition"),
("Concise.NativeFrameKernelMembership.code_accepted","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.full_statement_of_member","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.kernel_at_packet","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.kernel_at_source","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.kernel_in_history","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.native_statement_of_member","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.problem","Concise.NativeFrameKernelMembership","definition"),
("Concise.NativeFrameKernelMembership.solution_member","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.solution_member_history","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeFrameKernelMembership.solution_member_of_source","Concise.NativeFrameKernelMembership","theorem"),
("Concise.NativeKernelReturnCore.certificate","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.incorrect_multiplier_rejected","Concise.NativeKernelReturnCore","theorem"),
("Concise.NativeKernelReturnCore.kernel_accepted","Concise.NativeKernelReturnCore","theorem"),
("Concise.NativeKernelReturnCore.missing_unitary_premises_rejected","Concise.NativeKernelReturnCore","theorem"),
("Concise.NativeKernelReturnCore.mul0","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.mul1","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.multipliers","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.original","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.overlap","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.overlapProof","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.overlap_accepted","Concise.NativeKernelReturnCore","theorem"),
("Concise.NativeKernelReturnCore.premises","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.returned","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.u00","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.u01","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.u10","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.u11","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.w0","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.w1","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.z0","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnCore.z1","Concise.NativeKernelReturnCore","definition"),
("Concise.NativeKernelReturnMeaning.eval_original","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.eval_returned","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.kernel_of_accepted","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.premises_of_unitary","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation","Concise.NativeKernelReturnMeaning","definition"),
("Concise.NativeKernelReturnMeaning.whole_kernel","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.whole_kernel_of_accepted","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMembership.code","Concise.NativeKernelReturnMembership","definition"),
("Concise.NativeKernelReturnMembership.code_accepted","Concise.NativeKernelReturnMembership","theorem"),
("Concise.NativeKernelReturnMembership.full_statement_of_member","Concise.NativeKernelReturnMembership","theorem"),
("Concise.NativeKernelReturnMembership.native_statement_of_member","Concise.NativeKernelReturnMembership","theorem"),
("Concise.NativeKernelReturnMembership.problem","Concise.NativeKernelReturnMembership","definition"),
("Concise.NativeKernelReturnMembership.solution_member","Concise.NativeKernelReturnMembership","theorem"),
("Concise.NativeKernelReturnMembership.solution_member_history","Concise.NativeKernelReturnMembership","theorem"),
("Concise.NativeKernelReturnMembership.solution_member_of_source","Concise.NativeKernelReturnMembership","theorem"),
("Concise.NativeKernelReturnMembership.whole_kernel_of_member","Concise.NativeKernelReturnMembership","theorem"),
("Concise.NativeKernelReturnProblemCore.accepted","Concise.NativeKernelReturnProblemCore","theorem"),
("Concise.NativeKernelReturnProblemCore.problem","Concise.NativeKernelReturnProblemCore","definition"),
("Concise.NativeKernelReturnProblemMeaning.FullStatement","Concise.NativeKernelReturnProblemMeaning","definition"),
("Concise.NativeKernelReturnProblemMeaning.allParameters_self","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.firstPoint","Concise.NativeKernelReturnProblemMeaning","definition"),
("Concise.NativeKernelReturnProblemMeaning.full_of_accepted","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.holds_iff_matrices","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.matrixOf","Concise.NativeKernelReturnProblemMeaning","definition"),
("Concise.NativeKernelReturnProblemMeaning.matrix_at_valuation_iff","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.matrix_realized","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.premises_iff_unitary","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.problem_iff_full","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.secondPoint","Concise.NativeKernelReturnProblemMeaning","definition"),
("Concise.NativeCompanionCore.first.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeCompanionCore.second.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeEqualityCodecs.checkCode.match_1","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.problemCodec._proof_1","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.proofCodec._proof_1","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.proofFromWire._sunfold","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofFromWire._unsafe_rec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofFromWire.match_1","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofPayloadCodec._proof_1","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.proofPayloadCodec._proof_2","Concise.NativeEqualityCodecs","theorem"),
("Concise.NativeEqualityCodecs.proofPayloadCodec.match_1","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofToWire._sunfold","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofToWire._unsafe_rec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.proofToWire.match_1","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.termsFromWire._sunfold","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.termsFromWire._unsafe_rec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.termsFromWire.match_1","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.termsToWire._sunfold","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.termsToWire._unsafe_rec","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCodecs.termsToWire.match_1","Concise.NativeEqualityCodecs","definition"),
("Concise.NativeEqualityCore.Proof._sizeOf_1","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof._sizeOf_inst","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.add","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.below","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.brecOn","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.casesOn","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.conj","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.ctorElim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.ctorElimType","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.ctorIdx","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.ideal","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.inv","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.mul","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.neg","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.noConfusionType","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.premise","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.rec","Concise.NativeEqualityCore","recursor"),
("Concise.NativeEqualityCore.Proof.recOn","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.refl","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.symm","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.Proof.trans","Concise.NativeEqualityCore","constructor"),
("Concise.NativeEqualityCore.binary.eq_1","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.binary.eq_2","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.binary.match_1","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.cube.eq_1","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer._sunfold","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.infer._unsafe_rec","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.infer.eq_1","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_10","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_2","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_3","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_4","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_5","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_6","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_7","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_8","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_9","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.eq_def","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.infer.match_1","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.join.eq_1","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.join.eq_2","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.kernel.eq_1","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.lookup._sunfold","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.lookup._unsafe_rec","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.lookup.match_1","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.unary.eq_1","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.unary.eq_2","Concise.NativeEqualitySemantics","theorem"),
("Concise.NativeEqualityCore.unary.match_1","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityProblemCore.Problem._sizeOf_1","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem._sizeOf_inst","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.casesOn","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.ctorIdx","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.guards","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.left","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.mk","Concise.NativeEqualityProblemCore","constructor"),
("Concise.NativeEqualityProblemCore.Problem.noConfusion","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.noConfusionType","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.parameters","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.premises","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.rec","Concise.NativeEqualityProblemCore","recursor"),
("Concise.NativeEqualityProblemCore.Problem.recOn","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.right","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemSemantics.evalMatrix.eq_1","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeFrameKernelCore.mul0.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.mul1.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.original.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.pair00.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.pair01.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.pair10.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.pair11.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.phaseNorm.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.premises.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.problem.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.returned.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.trace.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.u00.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.u01.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.u10.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.u11.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.w0.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.w1.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.z0.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelCore.z1.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.directionOf.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.firstPoint.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.matrix_at_valuation_iff._simp_1_3","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.secondPoint.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation._proof_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_2","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_3","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_4","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_5","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_6","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_7","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.eq_8","Concise.NativeFrameKernelMeaning","theorem"),
("Concise.NativeFrameKernelMeaning.valuation.match_1","Concise.NativeFrameKernelMeaning","definition"),
("Concise.NativeGeometrySemantics.ContextHolds.eq_1","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeIdealSemantics.EqHolds.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.mul0.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.mul1.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.original.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.overlap.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.premises.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.returned.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.u00.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.u01.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.u10.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.u11.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.w0.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.w1.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.z0.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnCore.z1.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation._proof_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_2","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_3","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_4","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_5","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_6","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_7","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_8","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.eq_9","Concise.NativeKernelReturnMeaning","theorem"),
("Concise.NativeKernelReturnMeaning.valuation.match_1","Concise.NativeKernelReturnMeaning","definition"),
("Concise.NativeKernelReturnProblemCore.problem.eq_1","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.firstPoint.eq_1","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.matrixOf.eq_1","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.matrix_at_valuation_iff._simp_1_4","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeKernelReturnProblemMeaning.secondPoint.eq_1","Concise.NativeKernelReturnProblemMeaning","theorem"),
("Concise.NativeEqualityCore.Proof.add.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.add.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.add.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.brecOn.eq","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.brecOn.go","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.conj.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.conj.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.conj.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.ideal.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.ideal.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.ideal.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.inv.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.inv.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.inv.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.mul.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.mul.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.mul.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.neg.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.neg.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.neg.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.premise.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.premise.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.premise.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.refl.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.refl.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.refl.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.symm.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.symm.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.symm.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityCore.Proof.trans.elim","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.trans.noConfusion","Concise.NativeEqualityCore","definition"),
("Concise.NativeEqualityCore.Proof.trans.sizeOf_spec","Concise.NativeEqualityCore","theorem"),
("Concise.NativeEqualityProblemCore.Problem.mk._flat_ctor","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.mk.noConfusion","Concise.NativeEqualityProblemCore","definition"),
("Concise.NativeEqualityProblemCore.Problem.mk.sizeOf_spec","Concise.NativeEqualityProblemCore","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.binary.match_1.eq_1","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.binary.match_1.eq_2","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.binary.match_1.splitter","Concise.NativeEqualitySemantics","definition"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_1","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_10","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_2","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_3","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_4","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_5","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_6","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_7","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_8","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.eq_9","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.infer.match_1.splitter","Concise.NativeEqualitySemantics","definition"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.unary.match_1.eq_1","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.unary.match_1.eq_2","Concise.NativeEqualitySemantics","theorem"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.unary.match_1.splitter","Concise.NativeEqualitySemantics","definition"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_1","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_2","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_3","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_4","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_5","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_6","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_7","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.eq_8","Concise.NativeFrameKernelMeaning","theorem"),
("_private.Concise.NativeFrameKernelMeaning.0.Concise.NativeFrameKernelMeaning.valuation.match_1.splitter","Concise.NativeFrameKernelMeaning","definition"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_1","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_2","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_3","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_4","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_5","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_6","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_7","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_8","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.eq_9","Concise.NativeKernelReturnMeaning","theorem"),
("_private.Concise.NativeKernelReturnMeaning.0.Concise.NativeKernelReturnMeaning.valuation.match_1.splitter","Concise.NativeKernelReturnMeaning","definition"),
("_private.Concise.NativeEqualitySemantics.0.Concise.NativeEqualityCore.binary.match_1.splitter._sparseCasesOn_3","Concise.NativeEqualitySemantics","definition")]
  unless owned.size == expected.size && expected.all (fun r => owned.any (fun n => n.toString == r.1)) do
    throwError "Actual new-owned census differs from prototype: {owned.size}"
  for n in owned do
    let some idx := env.getModuleIdxFor? n | throwError "Missing owner {n}"
    unless expected.any (fun (name,m,k) => name == n.toString && m == env.header.moduleNames[idx]!.toString && k == (direct env n).kind) do
      throwError "Owner/kind mismatch {n}"
  let graph := buildGraph env owned
  let mut graphRows : Array Json := #[]
  for name in graph.names do
    let node := direct env name
    unless node.kind != "missing" do throwError "Missing graph constant {name}"
    let info := env.checked.get.find? name
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    graphRows := graphRows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson ((((env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx]!).getD Name.anonymous).toString)),
      ("kind", toJson node.kind), ("dependencies", toJson (node.dependencies.map Name.toString)),
      ("type_references", toJson (typeRefs.map Name.toString)),
      ("body_references", toJson (bodyRefs.map Name.toString))]
  IO.FS.writeFile (directory / "full-graph.json") (Json.arr graphRows).pretty
  logInfo m!"Exported {owned.size} owners and {graph.names.size} full dependency nodes"
  let memo := collectAll graph
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut rows : Array Json := #[]
  for name in owned do
    let builtin := (← collectAxioms name).qsort Name.lt
    let cached := sorted memo name
    unless builtin == cached do throwError "Builtin/memo mismatch {name}"
    let some idx := env.getModuleIdxFor? name | throwError "Missing owner"
    let module := env.header.moduleNames[idx]!
    unless builtin.all allowed.contains && (!coreModules.contains module || builtin.isEmpty) do
      throwError "Axiom policy failure {name}: {builtin}"
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson module.toString), ("kind", toJson (direct env name).kind),
      ("builtin_axioms", toJson (builtin.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
    IO.FS.writeFile (directory / "owned-progress.json") (Json.arr rows).pretty
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.pretty <| Json.mkObj [
    ("status", toJson "passed"), ("owned_count", toJson owned.size), ("rows", Json.arr rows),
    ("axiom_union", toJson ((graph.axioms.qsort Name.lt).map Name.toString)),
    ("core_modules", toJson (coreModules.map Name.toString)),
    ("full_graph_nodes", toJson graph.names.size), ("full_graph_edges", toJson graph.edgeCount)])
  logInfo m!"Kernel cohort audit passed: {owned.size} owned builtin/memo queries"
