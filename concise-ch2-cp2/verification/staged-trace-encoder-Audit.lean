import Lean
import TraceEncoder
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
  let roots : Array Name := #[`Concise.ConstructiveEncodersDraft.encodeTraceProof, `Concise.ConstructiveEncodersDraft.encodeTraceChildren]
  let bridges : Array Name := #[`Concise.ConstructiveEncodersDraft.encodeTraceProof_eq, `Concise.ConstructiveEncodersDraft.encodeTraceChildren_eq]
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.encodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]
  let required : Array Name := #[`Drk.Logicality.NativeArithmetic.encodeNProof, `Drk.Logicality.NativeArithmetic.encodeNFormula, `Drk.Logicality.NativeArithmetic.encodeATerm, `Drk.Logicality.NativeArithmetic.encodeEquation, `Nat.pair]
  let mut rows : Array Json := #[]
  let mut owned : Array Name := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `TraceEncoder do continue
    let axs := (← collectAxioms name).qsort Name.lt
    for ax in axs do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "Unexpected axiom {name}: {ax}"
    if !bridges.contains name && !axs.isEmpty then
      throwError "Unexpected axiom in executable/generated/computation declaration {name}: {axs}"
    owned := owned.push name
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axs.map Name.toString))])
  unless rows.size > 0 do throwError "No owned declarations"
  let allGraph := buildGraph env owned
  let memo := collectAll allGraph
  for name in owned do
    let builtin := (← collectAxioms name).qsort Name.lt
    unless builtin == sorted memo name do throwError "Builtin/memo mismatch {name}"
  IO.FS.writeFile "/private/tmp/CH2ConstructiveEncoders/owned-axioms.json" (Json.arr rows).pretty
  let mut routes : Array Json := #[]
  for root in roots do
    let g := buildGraph env #[root]
    unless g.axioms.isEmpty do throwError "Executable graph has axioms {root}: {g.axioms}"
    for n in forbidden do
      if g.nodes.contains n then throwError "Forbidden executable dependency {root} → {n}"
    for n in required do
      unless g.nodes.contains n do throwError "Missing executable dependency {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("nodes",toJson g.nodes.size),
      ("axioms",toJson (g.axioms.map Name.toString)),("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),("passed",toJson true)])
  let specs : Array (Name × Array Name) := #[(`Concise.ConstructiveEncodersDraft.encodeTraceProof_eq, #[`Concise.ConstructiveEncodersDraft.encodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceProof, `Drk.Logicality.NativeArithmetic.encodeTraceChildren]), (`Concise.ConstructiveEncodersDraft.encodeTraceChildren_eq, #[`Concise.ConstructiveEncodersDraft.encodeTraceChildren, `Concise.ConstructiveEncodersDraft.encodeTraceProof_eq, `Drk.Logicality.NativeArithmetic.encodeTraceChildren])]
  for (root,requiredBridge) in specs do
    let g := buildGraph env #[root]
    for n in requiredBridge do
      unless g.nodes.contains n do throwError "Missing exact equality dependency {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("nodes",toJson g.nodes.size),
      ("required",toJson (requiredBridge.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ConstructiveEncoders/routes.json" (Json.arr routes).pretty
  IO.FS.writeFile "/private/tmp/CH2ConstructiveEncoders/graph-summary.json"
    (Json.mkObj [("nodes",toJson allGraph.nodes.size),("edges",toJson allGraph.edgeCount),
      ("owned",toJson rows.size),("all_owned_builtin_memo_equal",toJson true)]).pretty
  logInfo m!"{rows.size} owned declarations audited, all non-bridge declarations []; {routes.size} routes passed"

set_option pp.universes true
#check @Concise.ConstructiveEncodersDraft.encodeTraceProof
#print axioms Concise.ConstructiveEncodersDraft.encodeTraceProof
#check @Concise.ConstructiveEncodersDraft.encodeTraceChildren
#print axioms Concise.ConstructiveEncodersDraft.encodeTraceChildren
#check @Concise.ConstructiveEncodersDraft.encode_base
#print axioms Concise.ConstructiveEncodersDraft.encode_base
#check @Concise.ConstructiveEncodersDraft.encode_closed
#print axioms Concise.ConstructiveEncodersDraft.encode_closed
#check @Concise.ConstructiveEncodersDraft.encode_conj
#print axioms Concise.ConstructiveEncodersDraft.encode_conj
#check @Concise.ConstructiveEncodersDraft.encode_left
#print axioms Concise.ConstructiveEncodersDraft.encode_left
#check @Concise.ConstructiveEncodersDraft.encode_right
#print axioms Concise.ConstructiveEncodersDraft.encode_right
#check @Concise.ConstructiveEncodersDraft.encode_exists
#print axioms Concise.ConstructiveEncodersDraft.encode_exists
#check @Concise.ConstructiveEncodersDraft.encode_bounded
#print axioms Concise.ConstructiveEncodersDraft.encode_bounded
#check @Concise.ConstructiveEncodersDraft.children_nil
#print axioms Concise.ConstructiveEncodersDraft.children_nil
#check @Concise.ConstructiveEncodersDraft.children_cons
#print axioms Concise.ConstructiveEncodersDraft.children_cons
#check @Concise.ConstructiveEncodersDraft.encodeTraceProof_eq
#print axioms Concise.ConstructiveEncodersDraft.encodeTraceProof_eq
#check @Concise.ConstructiveEncodersDraft.encodeTraceChildren_eq
#print axioms Concise.ConstructiveEncodersDraft.encodeTraceChildren_eq
