import Lean
import Concise.ConstructiveTraceChecker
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
  let modules : Array Name := #[`Concise.OptionLeafCore, `Concise.ConstructiveTreeChecker, `Concise.ConstructiveTraceChecker]
  let zeroRoots : Array Name := #[`Concise.OptionLeafCore.checkPair, `Concise.OptionLeafCore.checkEq, `Concise.OptionLeafCore.checkNe, `Concise.ConstructiveTreeChecker.checkClosedConstructive, `Concise.ConstructiveTreeChecker.checkClosedNeConstructive, `Concise.ConstructiveTreeChecker.inferAProofConstructive, `Concise.ConstructiveTreeChecker.inferNProofConstructive, `Concise.ConstructiveTreeChecker.checkNProofTreeConstructive, `Concise.ConstructiveTraceChecker.infer, `Concise.ConstructiveTraceChecker.checkChildren, `Concise.ConstructiveTraceChecker.check]
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axs ← collectAxioms name
    for a in axs do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected checker axiom {name}: {a}"
    if (zeroRoots.contains name || owner == `Concise.OptionLeafCore) && !axs.isEmpty then
      throwError "Constructive checker axiom {name}: {axs}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axs.map Name.toString))])
  unless rows.size == 94 do throwError "Unexpected owned declaration count {rows.size}"
  IO.FS.writeFile "/private/tmp/CH2ConstructiveIntegration/owned-axioms.json" (Json.arr rows).pretty
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Drk.Logicality.NativeArithmetic.scalarSection, `Drk.Logicality.NativeArithmetic.sectionProduct]
  let specs : Array (Name × Array Name) := #[(`Concise.OptionLeafCore.checkPair, #[]),
(`Concise.OptionLeafCore.checkEq, #[`Concise.OptionLeafCore.checkPair]),
(`Concise.OptionLeafCore.checkNe, #[`Concise.OptionLeafCore.checkPair]),
(`Concise.ConstructiveTreeChecker.checkClosedConstructive, #[`Concise.OptionLeafCore.checkEq, `Drk.Logicality.NativeArithmetic.closedValue]),
(`Concise.ConstructiveTreeChecker.checkClosedNeConstructive, #[`Concise.OptionLeafCore.checkNe, `Drk.Logicality.NativeArithmetic.closedValue]),
(`Concise.ConstructiveTreeChecker.inferAProofConstructive, #[`Concise.ConstructiveTreeChecker.checkClosedConstructive, `Drk.Logicality.NativeArithmetic.substituteEquation]),
(`Concise.ConstructiveTreeChecker.inferNProofConstructive, #[`Concise.ConstructiveTreeChecker.inferAProofConstructive, `Concise.ConstructiveTreeChecker.checkClosedNeConstructive, `Drk.Logicality.NativeArithmetic.substituteNFormula]),
(`Concise.ConstructiveTreeChecker.checkNProofTreeConstructive, #[`Concise.ConstructiveTreeChecker.inferNProofConstructive]),
(`Concise.ConstructiveTraceChecker.infer, #[`Concise.ConstructiveTreeChecker.inferNProofConstructive, `Drk.Logicality.NativeArithmetic.closedValue, `Drk.Logicality.NativeArithmetic.substituteNFormula, `Drk.Logicality.NativeArithmetic.boundedAt, `Concise.ConstructiveTraceChecker.checkChildren.match_1, `Drk.Logicality.NativeArithmetic.TraceProof.brecOn]),
(`Concise.ConstructiveTraceChecker.checkChildren, #[`Drk.Logicality.NativeArithmetic.substituteNFormula, `Concise.ConstructiveTraceChecker.infer.match_1, `Concise.ConstructiveTraceChecker.checkChildren.match_1, `Concise.ConstructiveTreeChecker.inferNProofConstructive, `Drk.Logicality.NativeArithmetic.TraceProof.brecOn_1, `Drk.Logicality.NativeArithmetic.boundedAt]),
(`Concise.ConstructiveTraceChecker.check, #[`Concise.ConstructiveTraceChecker.infer])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    unless rows.any (fun row => (row.getObjValAs? String "name").toOption == some root.toString) do
      throwError "Missing executable root {root}"
    let graph := buildGraph env #[root]
    unless graph.axioms.isEmpty do throwError "Executable graph has axioms {root}"
    for n in forbidden do
      if graph.nodes.contains n then throwError "Forbidden dependency {root} → {n}"
    for n in required do
      unless graph.nodes.contains n do throwError "Missing dependency {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("nodes",toJson graph.nodes.size),
      ("required",toJson (required.map Name.toString)),("forbidden",toJson (forbidden.map Name.toString)),
      ("axioms",toJson (graph.axioms.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ConstructiveIntegration/executable-routes.json" (Json.arr routes).pretty
  logInfo m!"{rows.size} owned declarations audited; {routes.size} executable routes passed with empty axioms"

set_option pp.universes true
#check @Concise.OptionLeafCore.checkPair
#check @Concise.OptionLeafCore.checkEq
#check @Concise.OptionLeafCore.checkNe
#check @Concise.OptionLeafCore.checkPair_none_left
#check @Concise.OptionLeafCore.checkPair_none_right
#check @Concise.OptionLeafCore.checkPair_some
#check @Concise.OptionLeafCore.checkEq_sound
#check @Concise.OptionLeafCore.checkNe_sound
#check @Concise.ConstructiveTreeChecker.checkClosedConstructive
#check @Concise.ConstructiveTreeChecker.checkClosedNeConstructive
#check @Concise.ConstructiveTreeChecker.inferAProofConstructive
#check @Concise.ConstructiveTreeChecker.inferNProofConstructive
#check @Concise.ConstructiveTreeChecker.checkClosed_eq
#check @Concise.ConstructiveTreeChecker.checkClosedNe_eq
#check @Concise.ConstructiveTreeChecker.inferAProof_eq
#check @Concise.ConstructiveTreeChecker.inferNProof_eq
#check @Concise.ConstructiveTreeChecker.checkNProofTreeConstructive
#check @Concise.ConstructiveTreeChecker.accepted_exactly
#check @Concise.ConstructiveTraceChecker.infer
#check @Concise.ConstructiveTraceChecker.checkChildren
#check @Concise.ConstructiveTraceChecker.infer_base
#check @Concise.ConstructiveTraceChecker.infer_closed
#check @Concise.ConstructiveTraceChecker.infer_conj
#check @Concise.ConstructiveTraceChecker.infer_left
#check @Concise.ConstructiveTraceChecker.infer_right
#check @Concise.ConstructiveTraceChecker.infer_exists
#check @Concise.ConstructiveTraceChecker.infer_bounded
#check @Concise.ConstructiveTraceChecker.children_nil
#check @Concise.ConstructiveTraceChecker.children_cons
#check @Concise.ConstructiveTraceChecker.infer_eq
#check @Concise.ConstructiveTraceChecker.children_eq
#check @Concise.ConstructiveTraceChecker.check
#check @Concise.ConstructiveTraceChecker.check_eq
#check @Concise.ConstructiveTraceChecker.accepted_exactly

open Drk.Logicality.NativeArithmetic Concise.ConstructiveTraceChecker in
#eval check (.base (.eq (.refl (.lit 0)))) (.equal (.lit 0) (.lit 0))
open Drk.Logicality.NativeArithmetic Concise.ConstructiveTraceChecker in
#eval check (.bounded 0 1 (.lit 1) (.equal (.ref 0) (.ref 0))
  [.base (.eq (.refl (.lit 0))), .base (.eq (.refl (.lit 1)))])
  (boundedAt 0 1 (.lit 1) (.equal (.ref 0) (.ref 0)))
open Drk.Logicality.NativeArithmetic Concise.ConstructiveTraceChecker in
#eval check (.bounded 0 1 (.lit 1) (.equal (.ref 0) (.ref 0))
  [.base (.eq (.refl (.lit 0))), .base (.eq (.refl (.lit 0)))])
  (boundedAt 0 1 (.lit 1) (.equal (.ref 0) (.ref 0)))
