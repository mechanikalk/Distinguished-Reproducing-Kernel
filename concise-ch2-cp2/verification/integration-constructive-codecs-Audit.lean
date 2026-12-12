import Lean
import Concise.ConstructiveCodeChecker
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
  let modules : Array Name := #[`Concise.ConstructiveArithmeticDecoder, `Concise.ConstructiveFormulaDecoder, `Concise.ConstructiveAProofDecoder, `Concise.ConstructiveNProofDecoder, `Concise.ConstructiveTraceDecoder, `Concise.ConstructiveCodeChecker]
  let publicNames : Array Name := #[`Concise.ConstructiveCodecs.decodeATermFuel, `Concise.ConstructiveCodecs.decodeATerm, `Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATermFuel_eq, `Concise.ConstructiveCodecs.decodeATerm_eq, `Concise.ConstructiveCodecs.decodeEquation_eq, `Concise.ConstructiveCodecs.decodeNFormulaFuel, `Concise.ConstructiveCodecs.decodeNFormula, `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq, `Concise.ConstructiveCodecs.decodeNFormula_eq, `Concise.ConstructiveCodecs.decodeAProofFuel, `Concise.ConstructiveCodecs.decodeAProof, `Concise.ConstructiveCodecs.decodeAProofFuel_eq, `Concise.ConstructiveCodecs.decodeAProof_eq, `Concise.ConstructiveCodecs.decodeNProofFuel, `Concise.ConstructiveCodecs.decodeNProof, `Concise.ConstructiveCodecs.decodeNProofFuel_eq, `Concise.ConstructiveCodecs.decodeNProof_eq, `Concise.ConstructiveCodecs.decodeTraceProofFuel, `Concise.ConstructiveCodecs.decodeTraceChildrenFuel, `Concise.ConstructiveCodecs.decodeTraceProof, `Concise.ConstructiveCodecs.decodeTraceChildren, `Concise.ConstructiveCodecs.decodeTraceProofFuel_eq, `Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq, `Concise.ConstructiveCodecs.decodeTraceProof_eq, `Concise.ConstructiveCodecs.decodeTraceChildren_eq, `Concise.ConstructiveCodecs.checkTraceProofCode, `Concise.ConstructiveCodecs.checkTraceProofCode_eq, `Concise.ConstructiveCodecs.accepted_exactly]
  let mut owned : Array (Name × ConstantInfo × Name) := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    if modules.contains owner then owned := owned.push (name,info,owner)
  unless owned.size == 114 do throwError "Wrong owned count {owned.size}"
  let graph := buildGraph env (owned.map fun (name,_,_) => name)
  for name in graph.names do
    if ((graph.nodes.find? name).getD ⟨#[],false,"missing"⟩).kind == "missing" then
      throwError "Missing actual dependency {name}"
  let results := collectAll graph
  let mut rows : Array Json := #[]
  for (name,info,owner) in owned do
    let axs := sorted results name
    for ax in axs do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "Unexpected axiom {name}: {ax}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axs.map Name.toString))])
  let mut validated : Array Json := #[]
  for n in publicNames do
    unless owned.any (fun (name,_,_) => name == n) do throwError "Missing public API {n}"
    let builtin := (← collectAxioms n).qsort Name.lt
    let cached := sorted results n
    unless builtin == cached do throwError "Memo/builtin mismatch {n}"
    validated := validated.push (Json.mkObj [("name",toJson n.toString),("axioms",toJson (builtin.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2CodecIntegration/owned-axioms.json" (Json.arr rows).pretty
  IO.FS.writeFile "/private/tmp/CH2CodecIntegration/memo-validation.json" (Json.mkObj [("owned",toJson owned.size),
    ("graph_nodes",toJson graph.nodes.size),("graph_edges",toJson graph.edgeCount),
    ("builtin_public_comparisons",Json.arr validated)]).pretty
  let execSpecs : Array (Name × Array Name × Array Name) := #[(`Concise.ConstructiveCodecs.decodeATermFuel, #[`Nat.unpair, `Drk.Logicality.NativeArithmetic.ATerm], #[`Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeATerm, #[`Nat.unpair, `Drk.Logicality.NativeArithmetic.ATerm], #[`Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeEquation, #[`Nat.unpair, `Drk.Logicality.NativeArithmetic.ATerm], #[`Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeNFormulaFuel, #[`Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm, `Nat.unpair, `Drk.Logicality.NativeArithmetic.NFormula], #[`Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeNFormula, #[`Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm, `Nat.unpair, `Drk.Logicality.NativeArithmetic.NFormula], #[`Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeAProofFuel, #[`Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm, `Nat.unpair, `Drk.Logicality.NativeArithmetic.AProof], #[`Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeAProof, #[`Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm, `Nat.unpair, `Drk.Logicality.NativeArithmetic.AProof], #[`Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeNProofFuel, #[`Concise.ConstructiveCodecs.decodeAProof, `Concise.ConstructiveCodecs.decodeNFormula, `Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm, `Nat.unpair, `Drk.Logicality.NativeArithmetic.NProof], #[`Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.checkNProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeNProof, #[`Concise.ConstructiveCodecs.decodeAProof, `Concise.ConstructiveCodecs.decodeNFormula, `Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm, `Nat.unpair, `Drk.Logicality.NativeArithmetic.NProof], #[`Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.checkNProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Nat.unpair_left_le, `Nat.unpair_right_le, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]),
(`Concise.ConstructiveCodecs.decodeTraceProofFuel, #[`Concise.ConstructiveCodecs.decodeNProof, `Concise.ConstructiveCodecs.decodeNFormula, `Concise.ConstructiveCodecs.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm, `Nat.unpair], #[`Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Nat.unpair_left_le, `Nat.unpair_right_le]),
(`Concise.ConstructiveCodecs.decodeTraceChildrenFuel, #[`Concise.ConstructiveCodecs.decodeNProof, `Nat.unpair], #[`Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Nat.unpair_left_le, `Nat.unpair_right_le]),
(`Concise.ConstructiveCodecs.decodeTraceProof, #[`Concise.ConstructiveCodecs.decodeTraceProofFuel], #[`Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Nat.unpair_left_le, `Nat.unpair_right_le]),
(`Concise.ConstructiveCodecs.decodeTraceChildren, #[`Concise.ConstructiveCodecs.decodeTraceChildrenFuel], #[`Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Nat.unpair_left_le, `Nat.unpair_right_le]),
(`Concise.ConstructiveCodecs.checkTraceProofCode, #[`Concise.ConstructiveCodecs.decodeTraceProof, `Concise.ConstructiveCodecs.decodeNFormula, `Concise.ConstructiveTraceChecker.check], #[`Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Nat.unpair_left_le, `Nat.unpair_right_le])]
  let bridgeSpecs : Array (Name × Array Name × Array Name) := #[(`Concise.ConstructiveCodecs.decodeATermFuel_eq, #[`Concise.ConstructiveCodecs.decodeATermFuel, `Drk.Logicality.NativeArithmetic.decodeATerm, `Nat.unpair_left_le, `Nat.unpair_right_le], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeATerm_eq, #[`Concise.ConstructiveCodecs.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeATerm, `Concise.ConstructiveCodecs.decodeATermFuel_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeEquation_eq, #[`Concise.ConstructiveCodecs.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeEquation, `Concise.ConstructiveCodecs.decodeATerm_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeNFormulaFuel_eq, #[`Concise.ConstructiveCodecs.decodeNFormulaFuel, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Concise.ConstructiveCodecs.decodeEquation_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeNFormula_eq, #[`Concise.ConstructiveCodecs.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeAProofFuel_eq, #[`Concise.ConstructiveCodecs.decodeAProofFuel, `Drk.Logicality.NativeArithmetic.decodeAProof, `Concise.ConstructiveCodecs.decodeATerm_eq, `Concise.ConstructiveCodecs.decodeEquation_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeAProof_eq, #[`Concise.ConstructiveCodecs.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Concise.ConstructiveCodecs.decodeAProofFuel_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeNProofFuel_eq, #[`Concise.ConstructiveCodecs.decodeNProofFuel, `Drk.Logicality.NativeArithmetic.decodeNProof, `Concise.ConstructiveCodecs.decodeAProof_eq, `Concise.ConstructiveCodecs.decodeNFormula_eq, `Concise.ConstructiveCodecs.decodeEquation_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeNProof_eq, #[`Concise.ConstructiveCodecs.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeNProof, `Concise.ConstructiveCodecs.decodeNProofFuel_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeTraceProofFuel_eq, #[`Concise.ConstructiveCodecs.decodeTraceProofFuel, `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Concise.ConstructiveCodecs.decodeNProof_eq, `Concise.ConstructiveCodecs.decodeNFormula_eq, `Concise.ConstructiveCodecs.decodeEquation_eq, `Concise.ConstructiveCodecs.decodeATerm_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq, #[`Concise.ConstructiveCodecs.decodeTraceChildrenFuel, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Concise.ConstructiveCodecs.decodeNProof_eq, `Concise.ConstructiveCodecs.decodeNFormula_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeTraceProof_eq, #[`Concise.ConstructiveCodecs.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceProof, `Concise.ConstructiveCodecs.decodeTraceProofFuel_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.decodeTraceChildren_eq, #[`Concise.ConstructiveCodecs.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.checkTraceProofCode_eq, #[`Concise.ConstructiveCodecs.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Concise.ConstructiveCodecs.decodeTraceProof_eq, `Concise.ConstructiveCodecs.decodeNFormula_eq, `Concise.ConstructiveTraceChecker.check_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]),
(`Concise.ConstructiveCodecs.accepted_exactly, #[`Concise.ConstructiveCodecs.checkTraceProofCode_eq], #[`Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct])]
  let mut routes : Array Json := #[]
  for (label,specs) in #[("executable",execSpecs),("equivalence",bridgeSpecs)] do
    for (root,required,forbidden) in specs do
      let g := buildGraph env #[root]
      let axs := sorted results root
      if label == "executable" && !axs.isEmpty then throwError "Executable axioms {root}: {axs}"
      for n in required do
        unless g.nodes.contains n do throwError "Missing {label} dependency {root} → {n}"
      for n in forbidden do
        if g.nodes.contains n then throwError "Forbidden {label} dependency {root} → {n}"
      routes := routes.push (Json.mkObj [("kind",toJson label),("root",toJson root.toString),
        ("required",toJson (required.map Name.toString)),("forbidden",toJson (forbidden.map Name.toString)),
        ("axioms",toJson (axs.map Name.toString)),("nodes",toJson g.nodes.size),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2CodecIntegration/routes.json" (Json.arr routes).pretty
  logInfo m!"{owned.size} owned declarations; {publicNames.size} exact builtin comparisons; {routes.size} routes passed"

set_option pp.universes true
#check @Concise.ConstructiveCodecs.decodeATermFuel
#check @Concise.ConstructiveCodecs.decodeATerm
#check @Concise.ConstructiveCodecs.decodeEquation
#check @Concise.ConstructiveCodecs.decodeATermFuel_eq
#check @Concise.ConstructiveCodecs.decodeATerm_eq
#check @Concise.ConstructiveCodecs.decodeEquation_eq
#check @Concise.ConstructiveCodecs.decodeNFormulaFuel
#check @Concise.ConstructiveCodecs.decodeNFormula
#check @Concise.ConstructiveCodecs.decodeNFormulaFuel_eq
#check @Concise.ConstructiveCodecs.decodeNFormula_eq
#check @Concise.ConstructiveCodecs.decodeAProofFuel
#check @Concise.ConstructiveCodecs.decodeAProof
#check @Concise.ConstructiveCodecs.decodeAProofFuel_eq
#check @Concise.ConstructiveCodecs.decodeAProof_eq
#check @Concise.ConstructiveCodecs.decodeNProofFuel
#check @Concise.ConstructiveCodecs.decodeNProof
#check @Concise.ConstructiveCodecs.decodeNProofFuel_eq
#check @Concise.ConstructiveCodecs.decodeNProof_eq
#check @Concise.ConstructiveCodecs.decodeTraceProofFuel
#check @Concise.ConstructiveCodecs.decodeTraceChildrenFuel
#check @Concise.ConstructiveCodecs.decodeTraceProof
#check @Concise.ConstructiveCodecs.decodeTraceChildren
#check @Concise.ConstructiveCodecs.decodeTraceProofFuel_eq
#check @Concise.ConstructiveCodecs.decodeTraceChildrenFuel_eq
#check @Concise.ConstructiveCodecs.decodeTraceProof_eq
#check @Concise.ConstructiveCodecs.decodeTraceChildren_eq
#check @Concise.ConstructiveCodecs.checkTraceProofCode
#check @Concise.ConstructiveCodecs.checkTraceProofCode_eq
#check @Concise.ConstructiveCodecs.accepted_exactly

open Drk.Logicality.NativeArithmetic
private def sameTrace (x y : Option TraceProof) : Bool := x.map encodeTraceProof == y.map encodeTraceProof
private def sameChildren (x y : Option (List TraceProof)) : Bool :=
  x.map encodeTraceChildren == y.map encodeTraceChildren
private def base0 : TraceProof := .base (.eq (.refl (.lit 0)))
private def base1 : TraceProof := .base (.eq (.refl (.lit 1)))
private def eq0 : NFormula := .equal (.lit 0) (.lit 0)
#eval sameTrace (Concise.ConstructiveCodecs.decodeTraceProof 0) (some base0)
#eval sameTrace (Concise.ConstructiveCodecs.decodeTraceProof 1) (some (.closedNotLess 0 (.lit 0) (.lit 0)))
#eval sameTrace (Concise.ConstructiveCodecs.decodeTraceProof 2) (some (.conj base0 base0))
#eval sameTrace (Concise.ConstructiveCodecs.decodeTraceProof 3) (some (.disjLeft base0 eq0))
#eval sameTrace (Concise.ConstructiveCodecs.decodeTraceProof 4) (some (.disjRight eq0 base0))
#eval sameTrace (Concise.ConstructiveCodecs.decodeTraceProof 5) (some (.existsIntro 0 0 eq0 base0))
#eval sameTrace (Concise.ConstructiveCodecs.decodeTraceProof 6) (some (.bounded 0 0 (.lit 0) eq0 []))
#eval sameChildren (Concise.ConstructiveCodecs.decodeTraceChildren 0) (some [])
#eval sameChildren (Concise.ConstructiveCodecs.decodeTraceChildren 1) (some [base0])
#eval sameChildren (Concise.ConstructiveCodecs.decodeTraceChildren 2) (some [base0,base0])
#eval (List.range 128).all fun n => sameTrace
  (Concise.ConstructiveCodecs.decodeTraceProof n) (decodeTraceProof n)
#eval (List.range 128).all fun n => sameChildren
  (Concise.ConstructiveCodecs.decodeTraceChildren n) (decodeTraceChildren n)
#eval Concise.ConstructiveCodecs.checkTraceProofCode 0 0
#eval !Concise.ConstructiveCodecs.checkTraceProofCode 0 1
#eval !Concise.ConstructiveCodecs.checkTraceProofCode 7 0
#eval !Concise.ConstructiveCodecs.checkTraceProofCode 6 0
private def row : NFormula := .equal (.ref 0) (.ref 0)
private def goodBounded : TraceProof := .bounded 0 1 (.lit 1) row [base0,base1]
private def badBounded : TraceProof := .bounded 0 1 (.lit 1) row [base0,base0]
#eval Concise.ConstructiveCodecs.checkTraceProofCode (encodeTraceProof goodBounded)
  (encodeNFormula (boundedAt 0 1 (.lit 1) row))
#eval !Concise.ConstructiveCodecs.checkTraceProofCode (encodeTraceProof badBounded)
  (encodeNFormula (boundedAt 0 1 (.lit 1) row))
private def body : NFormula := .equal (.ref 0) (.lit 1)
#eval Concise.ConstructiveCodecs.checkTraceProofCode
  (encodeTraceProof (.existsIntro 0 1 body base1)) (encodeNFormula (.existsReg 0 body))
#eval !Concise.ConstructiveCodecs.checkTraceProofCode
  (encodeTraceProof (.existsIntro 0 1 body base0)) (encodeNFormula (.existsReg 0 body))
#eval (List.range 32).all fun p => (List.range 16).all fun f =>
  Concise.ConstructiveCodecs.checkTraceProofCode p f == checkTraceProofCode p f
#eval (Concise.ConstructiveCodecs.decodeTraceProofFuel 0 0).isNone
#eval (Concise.ConstructiveCodecs.decodeTraceChildrenFuel 0 0).isNone
