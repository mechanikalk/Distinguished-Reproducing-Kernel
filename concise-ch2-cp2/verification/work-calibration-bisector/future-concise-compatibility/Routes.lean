import Lean
import Concise.SolutionMembership
import Concise.ConstructiveScopeLegacy
import Concise.ConstructiveScopeBridge
import Concise.ConstructiveCodeChecker
import Concise.ConstructiveCompleteness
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
def pathAvoiding (g : Graph) (root target excluded : Name) : Array Name := Id.run do
  let mut seen : NameHashSet := {}
  let mut queue : Array (Name × Array Name) := #[(root, #[root])]
  let mut cursor := 0
  while cursor < queue.size do
    let (n,path) := queue[cursor]!
    cursor := cursor + 1
    if n == target then return path
    if n == excluded || seen.contains n then continue
    seen := seen.insert n
    for dep in ((g.nodes.find? n).getD ⟨#[],false,"missing"⟩).dependencies do
      queue := queue.push (dep,path.push dep)
  return #[]
end ConciseAuditMemo

open Lean Elab Command ConciseAuditMemo in
run_cmd do
  let env ← getEnv
  let specs : Array (Name × Array Name × Array Name) := #[(`Concise.ConstructiveScope.complete,#[`Concise.ConstructiveScope.supported_of_check,`Concise.ConstructiveScope.supported_substitute,`Concise.ConstructiveScope.formulaRegisters_substitute,`Concise.ConstructiveScope.closedValue_of_registers_nil,`Concise.ConstructiveScope.children_from_derivations,`Concise.ConstructiveTraceChecker.infer,`Concise.ConstructiveSoundness.formula_substitution,`Drk.Logicality.NativeArithmetic.number_boundedAt],#[`Drk.Logicality.NativeArithmetic.termRegisters,`Drk.Logicality.NativeArithmetic.formulaRegisters,`Drk.Logicality.NativeArithmetic.TraceSupported,`Drk.Logicality.NativeArithmetic.traceSupported,`Drk.Logicality.NativeArithmetic.traceSupported_complete,`Drk.Logicality.NativeArithmetic.traceSupported_derivation,`Drk.Logicality.NativeArithmetic.inferTraceProof,`Drk.Logicality.NativeArithmetic.checkTraceProofCode,`Drk.Logicality.NativeArithmetic.decodeNFormula,`Concise.ConstructiveCompleteness.traceSupported_complete,`Concise.ConstructiveCompleteness.traceSupported_derivation]),(`Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs,#[`Concise.ConstructiveScope.complete,`Concise.ConstructiveScope.formulaClosed_legacy,`Concise.ConstructiveScope.traceSupported_legacy],#[`Drk.Logicality.NativeArithmetic.traceSupported_complete,`Drk.Logicality.NativeArithmetic.traceSupported_derivation,`Concise.ConstructiveCompleteness.traceSupported_complete,`Concise.ConstructiveCompleteness.traceSupported_derivation]),(`Concise.ScopeCompletenessLegacy.input_iff,#[`Concise.ConstructiveScope.formulaClosed_legacy,`Concise.ConstructiveScope.traceSupported_legacy],#[`Drk.Logicality.NativeArithmetic.traceSupported_complete,`Drk.Logicality.NativeArithmetic.traceSupported_derivation,`Concise.ConstructiveCompleteness.traceSupported_complete,`Concise.ConstructiveCompleteness.traceSupported_derivation]),(`Concise.ScopeCompletenessLegacy.supported_iff,#[`Concise.ConstructiveScope.supported_of_check,`Concise.ConstructiveScope.check_of_supported,`Concise.ConstructiveScope.recognized_legacy],#[`Drk.Logicality.NativeArithmetic.traceSupported_complete,`Drk.Logicality.NativeArithmetic.traceSupported_derivation,`Concise.ConstructiveCompleteness.traceSupported_complete,`Concise.ConstructiveCompleteness.traceSupported_derivation]),(`Concise.ConstructiveCompleteness.traceSupported_complete,#[`Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs,`Concise.ConstructiveScope.complete,`Concise.ConstructiveScope.derivation,`Concise.ConstructiveScope.supported_of_check,`Concise.ConstructiveScope.children_from_derivations,`Concise.ConstructiveScope.formulaClosed_legacy,`Concise.ConstructiveScope.traceSupported_legacy],#[`Concise.ConstructiveCompleteness.traceSupported_derivation,`Concise.ConstructiveCompleteness.children_from_derivations,`Concise.ConstructiveCompleteness.infer_closed_of_values,`Drk.Logicality.NativeArithmetic.traceSupported_sound,`Drk.Logicality.NativeArithmetic.traceSupported_complete,`Drk.Logicality.NativeArithmetic.traceSupported_derivation]),(`Concise.SolutionMembership.supported_source_iff,#[`Concise.ConstructiveCompleteness.traceSupported_complete,`Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs,`Concise.ConstructiveScope.complete,`Concise.ConstructiveEncoders.encodeTraceProof],#[`Concise.ConstructiveCompleteness.traceSupported_derivation,`Drk.Logicality.NativeArithmetic.traceSupported_complete]),(`Concise.SolutionMembership.checker_solution_iff,#[`Concise.SolutionMembership.supported_solution_iff,`Concise.ConstructiveCompleteness.traceSupported_complete,`Concise.ConstructiveScope.complete],#[`Concise.ConstructiveCompleteness.traceSupported_derivation,`Drk.Logicality.NativeArithmetic.traceSupported_complete])]
  let specs := specs.push (`Concise.ConstructiveCompleteness.traceSupported_derivation,
    #[`Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs,
      `Concise.ConstructiveScope.complete, `Concise.ConstructiveScope.derivation,
      `Concise.ConstructiveScope.traceSupported_legacy, `Concise.ConstructiveScope.recognized_legacy],
    #[`Drk.Logicality.NativeArithmetic.traceSupported_complete,
      `Drk.Logicality.NativeArithmetic.traceSupported_derivation,
      `Concise.ConstructiveCompleteness.traceSupported_complete,
      `Concise.ConstructiveCompleteness.children_from_derivations,
      `Concise.ConstructiveCompleteness.infer_closed_of_values])
  let some derivationInfo := env.find? `Concise.ConstructiveCompleteness.traceSupported_derivation
    | throwError "Missing wrapper"
  unless (derivationInfo.value? (allowOpaque := true)).get!.getUsedConstants.contains
      `Concise.ScopeCompletenessLegacy.complete_with_legacy_inputs do
    throwError "Missing direct canonical wrapper call"

  let mut output : Array Json := #[]
  for (root,required,forbidden) in specs do
    for n in #[root] ++ required ++ forbidden do
      unless env.contains n do throwError "Missing route constant {n}"
    let graph := buildGraph env #[root]
    let mut paths : Array Json := #[]
    for target in required do
      let path := pathTo graph root target
      if path.isEmpty then throwError "Missing required route {root} -> {target}"
      paths := paths.push <| Json.mkObj [("target",toJson target.toString),("path",toJson (path.map Name.toString))]
    for target in forbidden do
      unless (pathTo graph root target).isEmpty do throwError "Forbidden route {root} -> {target}"
    output := output.push <| Json.mkObj [("root",toJson root.toString),("required",toJson paths),
      ("forbidden_absent",toJson (forbidden.map Name.toString)),("passed",toJson true)]
  liftIO <| IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/future-concise-compatibility/routes.json" (Json.pretty <| Json.mkObj [("status",toJson "passed"),("routes",toJson output)])
  logInfo m!"Full routes passed {output.size}"
