import Lean
import Concise.ConstructiveWitness
set_option maxHeartbeats 0
namespace ConciseAuditMemo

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


def pathTo (g : Graph) (root target : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut queue : Array (Name × Array Name) := #[(root, #[root])]
  let mut cursor := 0
  while cursor < queue.size do
    let (n,path) := queue[cursor]!
    cursor := cursor + 1
    if n == target then return path
    if seen.contains n then continue
    seen := seen.insert n
    for dep in ((g.nodes.find? n).getD ⟨#[],false,"missing"⟩).dependencies do
      queue := queue.push (dep,path.push dep)
  return #[]
end ConciseAuditMemo


open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let mut owned : Array Name := #[]
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless #[`Concise.ConstructiveWitness].contains env.header.moduleNames[idx]! do continue
    let axs ← collectAxioms name
    let legacy := #[`Concise.ConstructiveWitness.accepted_encoded, `Concise.ConstructiveWitness.legacy_accepts_encoded].contains name
    if legacy then
      unless (axs.qsort Name.lt) == (#[`propext, `Quot.sound, `Classical.choice].qsort Name.lt) do throwError "Legacy axiom mismatch {name}: {axs}"
    else unless axs.isEmpty do throwError "Nonempty direct axioms {name}: {axs}"
    owned := owned.push name
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("axioms",toJson (axs.map Name.toString)),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | _ => "other"))])
  unless owned.size == 12 do throwError "Owned inventory mismatch {owned.size}"
  let forbidden := #[`Concise.ConstructiveWitness.accepted_encoded, `Concise.ConstructiveWitness.legacy_accepts_encoded,
    `Concise.ConstructiveEncoders.encodeTraceProof_eq, `Concise.ConstructiveEncoders.encodeTraceChildren_eq,
    `Concise.ConstructiveCodecs.decodeAProof_eq, `Concise.ConstructiveCodecs.decodeNProof_eq,
    `Concise.ConstructiveCodecs.decodeTraceProof_eq, `Concise.ConstructiveCodecs.decodeTraceChildren_eq,
    `Concise.ConstructiveCodecs.decodeATerm_eq, `Concise.ConstructiveCodecs.decodeEquation_eq,
    `Concise.ConstructiveCodecs.decodeNFormula_eq, `Concise.ConstructiveCodecs.checkTraceProofCode_eq,
    `Drk.Logicality.NativeArithmetic.decode_encodeAProof, `Drk.Logicality.NativeArithmetic.decode_encodeNProof,
    `Drk.Logicality.NativeArithmetic.decode_encodeTraceProof, `Drk.Logicality.NativeArithmetic.decode_encodeTraceChildren,
    `Drk.Logicality.NativeArithmetic.decode_encodeNFormula, `Drk.Logicality.NativeArithmetic.decode_encodeATerm,
    `Drk.Logicality.NativeArithmetic.decode_encodeEquation,
    `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNProof,
    `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren,
    `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceProofCode,
    `Drk.Logicality.NativeArithmetic.traceSupported_complete,
    `funext, `propext, `Quot.sound, `Classical.choice, `sorryAx]
  let directOwned := owned.filter (fun n => n != `Concise.ConstructiveWitness.accepted_encoded && n != `Concise.ConstructiveWitness.legacy_accepts_encoded)
  let graph := buildGraph env directOwned
  unless graph.axioms.isEmpty do throwError "Graph has axioms"
  for n in forbidden do
    if graph.nodes.contains n then throwError "Forbidden dependency {n}"
  IO.FS.writeFile "/private/tmp/CH2WitnessRoundtrip/Candidate/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[
    (`Concise.ConstructiveWitness.decodeAProof_encode, #[`Drk.Logicality.NativeArithmetic.encodeAProof,
      `Concise.ConstructiveCodecs.decodeAProof, `Concise.ConstructiveRoundtrip.decodeATerm_encode,
      `Concise.ConstructiveRoundtrip.decodeEquation_encode]),
    (`Concise.ConstructiveWitness.decodeNProof_encode, #[`Drk.Logicality.NativeArithmetic.encodeNProof,
      `Concise.ConstructiveCodecs.decodeNProof, `Concise.ConstructiveWitness.decodeAProof_encode,
      `Concise.ConstructiveRoundtrip.decodeNFormula_encode]),
    (`Concise.ConstructiveWitness.decode_encoded, #[`Concise.ConstructiveEncoders.encodeTraceProof,
      `Concise.ConstructiveCodecs.decodeTraceProof, `Concise.ConstructiveWitness.decodeNProof_encode,
      `Concise.ConstructiveCodecs.decodeTraceChildrenFuel]),
    (`Concise.ConstructiveWitness.decode_children_encoded, #[`Concise.ConstructiveEncoders.encodeTraceChildren,
      `Concise.ConstructiveCodecs.decodeTraceChildren, `Concise.ConstructiveWitness.decodeTraceProofFuel_encode]),
    (`Concise.ConstructiveWitness.check_encoded, #[`Concise.ConstructiveWitness.decode_encoded,
      `Concise.ConstructiveRoundtrip.decodeNFormula_encode, `Concise.ConstructiveTraceChecker.check]),
    (`Concise.ConstructiveWitness.accepted_encoded_structural, #[`Concise.ConstructiveWitness.check_encoded,
      `Concise.ConstructiveSoundness.accepted_iff_infer])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let g := buildGraph env #[root]
    for n in required do unless g.nodes.contains n do throwError "Missing {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),("forbidden",toJson (forbidden.map Name.toString)),
      ("axioms",Json.arr #[]),("passed",toJson true)])
  let legacySpecs : Array (Name × Array Name) := #[
    (`Concise.ConstructiveWitness.accepted_encoded,
      #[`Concise.ConstructiveWitness.accepted_encoded_structural, `Concise.ConstructiveTraceChecker.infer_eq]),
    (`Concise.ConstructiveWitness.legacy_accepts_encoded,
      #[`Concise.ConstructiveWitness.accepted_encoded, `Concise.ConstructiveCodecs.checkTraceProofCode_eq])]
  let noOldEncoded := #[`Drk.Logicality.NativeArithmetic.decode_encodeAProof,
    `Drk.Logicality.NativeArithmetic.decode_encodeNProof, `Drk.Logicality.NativeArithmetic.decode_encodeTraceProof,
    `Drk.Logicality.NativeArithmetic.decode_encodeTraceChildren, `Drk.Logicality.NativeArithmetic.decode_encodeNFormula,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode_encode, `Concise.ConstructiveEncoders.encodeTraceProof_eq,
    `Drk.Logicality.NativeArithmetic.traceSupported_complete]
  for (root,required) in legacySpecs do
    let g := buildGraph env #[root]
    for n in required do unless g.nodes.contains n do throwError "Missing legacy route {root} → {n}"
    for n in noOldEncoded do if g.nodes.contains n then throwError "Legacy wrapper used old encoded theorem {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),("forbidden",toJson (noOldEncoded.map Name.toString)),
      ("axioms",toJson ((← collectAxioms root).map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2WitnessRoundtrip/Candidate/routes.json" (Json.arr routes).pretty
  logInfo m!"Passed {owned.size} owned declarations (10 empty,2 legacy standard3) and {routes.size} exact implementation routes"
