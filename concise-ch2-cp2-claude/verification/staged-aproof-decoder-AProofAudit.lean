import Lean
import AProofDecoder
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
  let roots : Array Name := #[``Concise.ConstructiveCodecsDraft.decodeAProofFuel,
    ``Concise.ConstructiveCodecsDraft.decodeAProof]
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `AProofDecoder do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "Unexpected axiom {name}: {ax}"
    if roots.contains name && !axs.isEmpty then throwError "Executable proof decoder axiom {name}: {axs}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axs.map Name.toString))])
  unless rows.size > 0 do throwError "No owned declarations"
  IO.FS.writeFile "/private/tmp/CH2ConstructiveCodecs/aproof-owned-axioms.json" (Json.arr rows).pretty
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.decodeAProof,
    `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.decodeEquation,
    `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed,
    `Nat.unpair_left_le, `Nat.unpair_right_le,
    `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds,
    `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula]
  let required : Array Name := #[`Concise.ConstructiveCodecsDraft.decodeEquation,
    `Concise.ConstructiveCodecsDraft.decodeATerm,
    `Nat.unpair, `Drk.Logicality.NativeArithmetic.AProof]
  let mut routes : Array Json := #[]
  for root in roots do
    let g := buildGraph env #[root]
    unless g.axioms.isEmpty do throwError "Proof decoder graph has axioms {root}: {g.axioms}"
    for n in forbidden do
      if g.nodes.contains n then throwError "Forbidden proof decoder dependency {root} → {n}"
    for n in required do
      unless g.nodes.contains n do throwError "Missing proof decoder dependency {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("nodes",toJson g.nodes.size),
      ("axioms",toJson (g.axioms.map Name.toString)),("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ConstructiveCodecs/aproof-executable-routes.json" (Json.arr routes).pretty
  logInfo m!"{rows.size} arithmetic-proof-owned declarations audited; both executable roots and full graphs have []"

set_option pp.universes true
#check @Concise.ConstructiveCodecsDraft.decodeAProofFuel
#check @Concise.ConstructiveCodecsDraft.decodeAProof
#check @Concise.ConstructiveCodecsDraft.decodeAProofFuel_eq
#check @Concise.ConstructiveCodecsDraft.decodeAProof_eq

open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 0 == some (.refl (.lit 0))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 1 == some (.closed (.lit 0, .lit 0))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 2 == some (.symm (.refl (.lit 0)))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 3 == some (.trans (.refl (.lit 0)) (.refl (.lit 0)))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 4 == some (.plus (.refl (.lit 0)) (.refl (.lit 0)))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 5 == some (.times (.refl (.lit 0)) (.refl (.lit 0)))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 6 == some (.inst 0 (.lit 0) (.refl (.lit 0)))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 7 == some (.addComm (.lit 0) (.lit 0))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 470 == some (.inst 7 (.ref 0) (.refl (.lit 0)))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 129 == some (.closed (.lit 0, .lit 1))
open Drk.Logicality.NativeArithmetic in
#eval Concise.ConstructiveCodecsDraft.decodeAProof 8195 == some (.trans (.refl (.lit 0)) (.refl (.lit 1)))
#eval (List.range 256).all (fun n => Concise.ConstructiveCodecsDraft.decodeAProof n ==
  Drk.Logicality.NativeArithmetic.decodeAProof n)
#eval Concise.ConstructiveCodecsDraft.decodeAProofFuel 0 0 == none
