import Lean
import FullRoundtrip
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
    unless #[`PointwiseSqrt, `ConstructiveDivision, `ConstructiveBounds, `Amgm, `ConstructiveSqrt, `SqrtEntry, `ConstructiveShift, `ConstructiveLog2, `PairingBounds, `PairingInverse, `FullRoundtrip].contains env.header.moduleNames[idx]! do continue
    let axs ← collectAxioms name
    unless axs.isEmpty do throwError "Nonempty owned axioms {name}: {axs}"
    owned := owned.push name
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("axioms",toJson (axs.map Name.toString)),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | .defnInfo _ => "definition" | _ => "other"))])
  unless owned.size ≥ 56 do throwError "Missing declarations"
  let forbidden := #[`Nat.sqrt.iter.eq_def, `Nat.sqrt.iter.eq_1,
    `WellFounded.Nat.fix_eq, `WellFounded.Nat.fix.go_congr,
    `Nat.div_eq, `Nat.mod_eq, `Nat.modCore_eq, `Nat.modCore_eq_mod,
    `Nat.mul_add_div, `Nat.mul_add_mod, `Nat.div_eq_of_lt, `Nat.mod_eq_of_lt,
    `Nat.unpair_pair, `Nat.sqrt_add_eq, `Nat.eq_sqrt, `Nat.sqrt_le, `Nat.lt_succ_sqrt,
    `Nat.sqrt.iter_sq_le, `Nat.sqrt.lt_iter_succ_sq, `Nat.lt_log2_self,
    `Nat.log2_def, `Nat.log2_terminates, `Nat.shiftLeft_eq, `Nat.one_shiftLeft,
    `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation,
    `Drk.Logicality.NativeArithmetic.decodeNFormula,
    `Drk.Logicality.NativeArithmetic.decode_encodeATerm,
    `Drk.Logicality.NativeArithmetic.decode_encodeEquation,
    `Drk.Logicality.NativeArithmetic.decode_encodeNFormula,
    `Concise.ConstructiveCodecs.decodeATermFuel_eq, `Concise.ConstructiveCodecs.decodeATerm_eq,
    `Concise.ConstructiveCodecs.decodeEquation_eq, `Concise.ConstructiveCodecs.decodeNFormulaFuel_eq,
    `Concise.ConstructiveCodecs.decodeNFormula_eq,
    `Concise.ConstructiveRoundtrip.decodeNFormula_encode,
    `Concise.ConstructiveRoundtripDraft.decodeNFormula_encode,
    `funext, `propext, `Quot.sound, `Classical.choice, `sorryAx]
  let graph := buildGraph env owned
  unless graph.axioms.isEmpty do throwError "Graph has axioms"
  for n in forbidden do
    if graph.nodes.contains n then throwError "Forbidden dependency {n}"
  IO.FS.writeFile "/private/tmp/CH2RoundtripReduction/owned-axioms.json" (Json.arr rows).pretty
  let specs : Array (Name × Array Name) := #[
    (`Concise.RoundtripReductionDraft.sqrt_iter_unroll, #[`Nat.sqrt.iter,
      `WellFounded.Nat.fix.go, `Concise.RoundtripReductionDraft.newton_go_congr]),
    (`Concise.RoundtripReductionDraft.tagged_div, #[`Nat.div, `Nat.div.go,
      `Concise.RoundtripReductionDraft.div_unroll, `Concise.RoundtripReductionDraft.div_go_congr]),
    (`Concise.RoundtripReductionDraft.tagged_mod, #[`Nat.mod, `Nat.modCore, `Nat.modCore.go,
      `Concise.RoundtripReductionDraft.mod_unroll, `Concise.RoundtripReductionDraft.mod_go_congr]),
    (`Concise.RoundtripReductionDraft.unpair_pair, #[`Nat.pair, `Nat.unpair, `Nat.sqrt,
      `Concise.RoundtripReductionDraft.sqrt_iter_unroll,
      `Concise.RoundtripReductionDraft.initial_sqrt_guess_upper,
      `Concise.RoundtripReductionDraft.log_fuel_upper]),
    (`Concise.RoundtripReductionDraft.decodeATerm_encode, #[`Concise.ConstructiveCodecs.decodeATerm,
      `Drk.Logicality.NativeArithmetic.encodeATerm, `Concise.RoundtripReductionDraft.unpair_pair]),
    (`Concise.RoundtripReductionDraft.decodeEquation_encode, #[`Concise.ConstructiveCodecs.decodeEquation,
      `Drk.Logicality.NativeArithmetic.encodeEquation, `Concise.RoundtripReductionDraft.decodeATerm_encode]),
    (`Concise.RoundtripReductionDraft.decodeNFormula_encode, #[`Concise.ConstructiveCodecs.decodeNFormula,
      `Concise.ConstructiveCodecs.decodeNFormulaFuel, `Drk.Logicality.NativeArithmetic.encodeNFormula,
      `Concise.RoundtripReductionDraft.decodeEquation_encode,
      `Concise.RoundtripReductionDraft.code_child_lt, `Concise.RoundtripReductionDraft.tagged_div,
      `Concise.RoundtripReductionDraft.tagged_mod, `Concise.RoundtripReductionDraft.unpair_pair])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let g := buildGraph env #[root]
    for n in required do unless g.nodes.contains n do throwError "Missing {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),
      ("required",toJson (required.map Name.toString)),("forbidden",toJson (forbidden.map Name.toString)),
      ("axioms",Json.arr #[]),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2RoundtripReduction/routes.json" (Json.arr routes).pretty
  logInfo m!"Passed {owned.size} owned empty-axiom checks and {routes.size} exact implementation routes"
