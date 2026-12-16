import NativeJointCompositionalAccepted
import Lean

set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace CompositionalAcceptedAudit
open Lean

structure Node where
  dependencies : Array Name
  kind : String

def direct (env : Environment) (name : Name) : Node :=
  match env.checked.get.find? name with
  | some (.axiomInfo v) => ⟨v.type.getUsedConstants, "axiom"⟩
  | some (.defnInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, "definition"⟩
  | some (.thmInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, "theorem"⟩
  | some (.opaqueInfo v) => ⟨v.type.getUsedConstants ++ v.value.getUsedConstants, "opaque"⟩
  | some (.quotInfo v) => ⟨v.type.getUsedConstants, "quotient"⟩
  | some (.ctorInfo v) => ⟨v.type.getUsedConstants, "constructor"⟩
  | some (.recInfo v) => ⟨v.type.getUsedConstants, "recursor"⟩
  | some (.inductInfo v) => ⟨v.type.getUsedConstants ++ v.ctors.toArray, "inductive"⟩
  | none => ⟨#[], "missing"⟩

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
      axioms := if node.kind == "axiom" then graph.axioms.push name else graph.axioms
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
      results := results.insert name (((results.find? name).getD #[]).push axiomName)
      pending := pending ++ (graph.reverse.find? name).getD #[]
  return results

def moduleOf (env : Environment) (n : Name) : Name :=
  ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i]!).getD Name.anonymous

def category (n : Name) (kind : String) : String :=
  let s := n.toString
  if n.getPrefix == `Concise.NativeJointCompositionalCertificate && s.startsWith "Concise.NativeJointCompositionalCertificate.cAccepted" && kind == "theorem" then
    "proof_node_acceptance"
  else if s == "Concise.NativeJointCompositionalCertificate.exact_raw_certificate" then "root_proof_identity"
  else if s == "Concise.NativeJointCompositionalCertificate.emitted_root_accepted" || s == "Concise.NativeJointCompositionalCertificate.accepted" then
    "root_checker_acceptance"
  else if kind == "theorem" then "generated_verification_helper"
  else "syntax_data_or_computational_definition"

end CompositionalAcceptedAudit

open Lean Elab Command CompositionalAcceptedAudit in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/compositional-accepted/audit_2"
  let ownedModules : Array Name := #[ `NativeJointCompositionalChunk000, `NativeJointCompositionalChunk001, `NativeJointCompositionalChunk002, `NativeJointCompositionalChunk003, `NativeJointCompositionalChunk004, `NativeJointCompositionalChunk005, `NativeJointCompositionalChunk006, `NativeJointCompositionalChunk007, `NativeJointCompositionalChunk008, `NativeJointCompositionalChunk009, `NativeJointCompositionalChunk010, `NativeJointCompositionalChunk011, `NativeJointCompositionalChunk012, `NativeJointCompositionalChunk013, `NativeJointCompositionalChunk014, `NativeJointCompositionalChunk015, `NativeJointCompositionalChunk016, `NativeJointCompositionalChunk017, `NativeJointCompositionalChunk018, `NativeJointCompositionalChunk019, `NativeJointCompositionalChunk020, `NativeJointCompositionalChunk021, `NativeJointCompositionalChunk022, `NativeJointCompositionalChunk023, `NativeJointCompositionalChunk024, `NativeJointCompositionalChunk025, `NativeJointCompositionalChunk026, `NativeJointCompositionalChunk027, `NativeJointCompositionalChunk028, `NativeJointCompositionalChunk029, `NativeJointCompositionalChunk030, `NativeJointCompositionalChunk031, `NativeJointCompositionalChunk032, `NativeJointCompositionalChunk033, `NativeJointCompositionalChunk034, `NativeJointCompositionalChunk035, `NativeJointCompositionalIdentity, `NativeJointCompositionalAccepted, `NativeJointSpecificationLiteral ]
  let env ← getEnv
  IO.FS.writeFile (directory / "imported-modules.json")
    (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
  unless env.header.moduleNames.all (fun n =>
      !(n.toString.startsWith "Mathlib" || n.toString.startsWith "Drk")) do
    throwError "Forbidden Mathlib/Drk import"
  let names := (env.constants.toList.filterMap fun (n, _) =>
    if ownedModules.contains (moduleOf env n) then some n else none).toArray.qsort Name.lt
  unless names.size > 0 do throwError "Empty owned inventory"
  IO.FS.writeFile (directory / "compiled-inventory.json")
    (Json.pretty <| toJson (names.map Name.toString))
  let mut fingerprints : Array Json := #[]
  for n in names do
    let info := env.checked.get.find? n
    fingerprints := fingerprints.push <| Json.mkObj [
      ("name", toJson n.toString), ("module", toJson (moduleOf env n).toString),
      ("type_expr_structural_hash", toJson (info.map fun i => (hash i.type).toNat)),
      ("body_expr_structural_hash", toJson ((info.bind fun i => i.value? (allowOpaque := true)).map fun e => (hash e).toNat)),
      ("universe_parameters", toJson (((info.map fun i => i.levelParams).getD []).map Name.toString))]
  IO.FS.writeFile (directory / "owned-expression-fingerprints.json") (Json.arr fingerprints).pretty
  let graph := buildGraph env names
  let memo := collectAll graph
  let mut graphRows : Array Json := #[]
  for n in graph.names do
    let node := (graph.nodes.find? n).getD ⟨#[], "missing"⟩
    unless node.kind != "missing" do throwError "Missing graph declaration: {n}"
    let info := env.checked.get.find? n
    let typeRefs := (info.map fun i => i.type.getUsedConstants).getD #[]
    let bodyRefs := ((info.bind fun i => i.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    unless typeRefs.all (fun x => node.dependencies.contains x) &&
        bodyRefs.all (fun x => node.dependencies.contains x) do
      throwError "Incomplete type/body graph edges: {n}"
    graphRows := graphRows.push <| Json.mkObj [
      ("name", toJson n.toString), ("kind", toJson node.kind),
      ("module", toJson (moduleOf env n).toString),
      ("dependencies", toJson (node.dependencies.map Name.toString)),
      ("type_references", toJson (typeRefs.map Name.toString)),
      ("body_references", toJson (bodyRefs.map Name.toString))]
  IO.FS.writeFile (directory / "full-graph.json") (Json.arr graphRows).pretty
  let mut rows : Array Json := #[]
  for i in [:names.size] do
    let n := names[i]!
    let axes := (← collectAxioms n).qsort Name.lt
    let cached := ((memo.find? n).getD #[]).qsort Name.lt
    unless axes == cached do throwError "Builtin/memo axiom mismatch: {n}"
    unless axes.isEmpty do throwError "Nonempty axiom set: {n}: {axes}"
    let kind := (direct env n).kind
    rows := rows.push <| Json.mkObj [
      ("name", toJson n.toString), ("module", toJson (moduleOf env n).toString),
      ("kind", toJson kind), ("category", toJson (category n kind)),
      ("builtin_axioms", toJson (axes.map Name.toString)),
      ("memoized_axioms", toJson (cached.map Name.toString)), ("equal", toJson true)]
    if (i + 1) % 256 == 0 || i + 1 == names.size then
      IO.FS.writeFile (directory / "progress.json") (Json.mkObj [
        ("checked_owned", toJson (i + 1)), ("total_owned", toJson names.size),
        ("last", toJson n.toString)]).pretty
      IO.println s!"Axiom audit {i + 1}/{names.size}"
  IO.FS.writeFile (directory / "owned-axioms.json") (Json.mkObj [
    ("status", toJson "passed"), ("owned_count", toJson names.size),
    ("graph_nodes", toJson graph.names.size), ("graph_edges", toJson graph.edgeCount),
    ("rows", Json.arr rows)]).pretty
  logInfo m!"Audited {names.size} owned data/verification declarations; {graph.names.size} graph nodes. These counts are not distinct mathematical propositions."
