import Lean
import FormulaRoundtripDraft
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
  for (name,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless #[`PairingRoundtripDraft, `FormulaRoundtripDraft].contains env.header.moduleNames[idx]! do continue
    owned := owned.push name
  unless owned.size ≥ 20 do throwError "Missing owned declarations"
  let graph := buildGraph env owned
  let memo := collectAll graph
  let forbidden := #[`Classical.choice, `sorryAx,
    `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation,
    `Drk.Logicality.NativeArithmetic.decodeNFormula,
    `Drk.Logicality.NativeArithmetic.decode_encodeATerm,
    `Drk.Logicality.NativeArithmetic.decode_encodeEquation,
    `Drk.Logicality.NativeArithmetic.decode_encodeNFormula,
    `Drk.Logicality.NativeArithmetic.encodeATerm_injective,
    `Drk.Logicality.NativeArithmetic.encodeNFormula_injective,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode,
    `Drk.Logicality.NativeArithmetic.checkTraceProofCode_sound_number,
    `Concise.ConstructiveCodecs.decodeATermFuel_eq,
    `Concise.ConstructiveCodecs.decodeATerm_eq,
    `Concise.ConstructiveCodecs.decodeEquation_eq,
    `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq,
    `Concise.ConstructiveCodecs.decodeNFormula_eq,
    `Concise.ConstructiveWitness.decode_encoded,
    `Concise.ConstructiveWitness.check_encoded,
    `Concise.ConstructiveWitness.accepted_encoded,
    `Nat.unpair_pair, `Nat.unpair_left_le, `Nat.unpair_right_le,
    `Nat.sqrt.iter_sq_le, `Nat.sqrt.lt_iter_succ_sq,
    `Nat.sqrt_le, `Nat.lt_succ_sqrt, `Nat.eq_sqrt, `Nat.sqrt_add_eq]
  for n in forbidden do
    if graph.nodes.contains n then
      throwError "Forbidden owned dependency {n}"
  let mut rows : Array Json := #[]
  for name in owned do
    let axs := (← collectAxioms name).qsort Name.lt
    unless axs == sorted memo name do throwError "Memo/builtin mismatch {name}"
    for ax in axs do
      unless #[``propext, ``Quot.sound].contains ax do throwError "Unexpected axiom {name}: {ax}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("axioms",toJson (axs.map Name.toString)),
      ("kind",toJson (direct env name).kind),
      ("axiom_paths",toJson (axs.map fun ax => (pathTo graph name ax).map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2FormulaRoundtrip/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[
    (`Concise.ConstructiveRoundtripDraft.decodeATerm_encode,
      #[`Concise.ConstructiveRoundtripDraft.decodeATermFuel_encode,
        `Concise.ConstructiveCodecs.decodeATerm, `Concise.ConstructiveCodecs.decodeATermFuel,
        `Drk.Logicality.NativeArithmetic.encodeATerm, `Concise.ConstructiveRoundtripDraft.unpair_pair]),
    (`Concise.ConstructiveRoundtripDraft.decodeEquation_encode,
      #[`Concise.ConstructiveRoundtripDraft.decodeATerm_encode,
        `Concise.ConstructiveCodecs.decodeEquation, `Drk.Logicality.NativeArithmetic.encodeEquation]),
    (`Concise.ConstructiveRoundtripDraft.decodeNFormula_encode,
      #[`Concise.ConstructiveRoundtripDraft.decodeNFormulaFuel_encode,
        `Concise.ConstructiveRoundtripDraft.decodeEquation_encode,
        `Concise.ConstructiveCodecs.decodeNFormula, `Concise.ConstructiveCodecs.decodeNFormulaFuel,
        `Drk.Logicality.NativeArithmetic.encodeNFormula,
        `Concise.ConstructiveRoundtripDraft.unpair_pair, `Nat.pair, `Nat.unpair])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let g := buildGraph env #[root]
    for n in required do
      unless g.nodes.contains n do throwError "Missing required {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),
      ("axioms",toJson (g.axioms.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2FormulaRoundtrip/routes.json" (Json.arr routes).pretty
  logInfo m!"Passed {owned.size} exhaustive owned axiom checks and {routes.size} direct roundtrip routes"
