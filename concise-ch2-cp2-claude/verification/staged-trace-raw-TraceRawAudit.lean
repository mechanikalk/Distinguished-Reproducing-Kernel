import Lean
import RawCodeChecker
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
  let roots : Array Name := #[`Concise.ConstructiveCodecsDraft.decodeTraceProofFuel, `Concise.ConstructiveCodecsDraft.decodeTraceChildrenFuel, `Concise.ConstructiveCodecsDraft.decodeTraceProof, `Concise.ConstructiveCodecsDraft.decodeTraceChildren, `Concise.ConstructiveCodecsDraft.checkTraceProofCode]
  let modules : Array Name := #[`TraceDecoder, `RawCodeChecker]
  let mut rows : Array Json := #[]
  for (name,info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx]!
    unless modules.contains owner do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
        throwError "Unexpected axiom {name}: {ax}"
    if roots.contains name && !axs.isEmpty then throwError "Executable decoder/checker axiom {name}: {axs}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("module",toJson owner.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axs.map Name.toString))])
  unless rows.size > 0 do throwError "No owned declarations"
  IO.FS.writeFile "/private/tmp/CH2ConstructiveCodecs/trace-raw-owned-axioms.json" (Json.arr rows).pretty
  let forbidden : Array Name := #[`Drk.Logicality.NativeArithmetic.decodeTraceProof, `Drk.Logicality.NativeArithmetic.decodeTraceChildren, `Drk.Logicality.NativeArithmetic.decodeNProof, `Drk.Logicality.NativeArithmetic.decodeAProof, `Drk.Logicality.NativeArithmetic.decodeNFormula, `Drk.Logicality.NativeArithmetic.decodeEquation, `Drk.Logicality.NativeArithmetic.decodeATerm, `Drk.Logicality.NativeArithmetic.checkTraceProofCode, `Drk.Logicality.NativeArithmetic.checkTraceProof, `Drk.Logicality.NativeArithmetic.inferTraceProof, `Drk.Logicality.NativeArithmetic.checkTraceChildren, `Drk.Logicality.NativeArithmetic.inferNProof, `Drk.Logicality.NativeArithmetic.inferAProof, `Drk.Logicality.NativeArithmetic.checkClosed, `Drk.Logicality.NativeArithmetic.checkClosedNe, `Drk.Logicality.NativeArithmetic.denoteA, `Drk.Logicality.NativeArithmetic.ArithmeticHolds, `Drk.Logicality.NativeArithmetic.NativeFormula, `Drk.Logicality.NativeArithmetic.numberFormula, `Nat.unpair_left_le, `Nat.unpair_right_le]
  let specs : Array (Name × Array Name) := #[(`Concise.ConstructiveCodecsDraft.decodeTraceProofFuel, #[`Concise.ConstructiveCodecsDraft.decodeNProof, `Concise.ConstructiveCodecsDraft.decodeNFormula, `Concise.ConstructiveCodecsDraft.decodeEquation, `Concise.ConstructiveCodecsDraft.decodeATerm, `Nat.unpair]),
(`Concise.ConstructiveCodecsDraft.decodeTraceChildrenFuel, #[`Concise.ConstructiveCodecsDraft.decodeNProof, `Nat.unpair]),
(`Concise.ConstructiveCodecsDraft.decodeTraceProof, #[`Concise.ConstructiveCodecsDraft.decodeTraceProofFuel]),
(`Concise.ConstructiveCodecsDraft.decodeTraceChildren, #[`Concise.ConstructiveCodecsDraft.decodeTraceChildrenFuel]),
(`Concise.ConstructiveCodecsDraft.checkTraceProofCode, #[`Concise.ConstructiveCodecsDraft.decodeTraceProof, `Concise.ConstructiveCodecsDraft.decodeNFormula, `Concise.ConstructiveTraceChecker.check])]
  let mut routes : Array Json := #[]
  for (root,required) in specs do
    let g := buildGraph env #[root]
    unless g.axioms.isEmpty do throwError "Executable graph has axioms {root}: {g.axioms}"
    for n in forbidden do
      if g.nodes.contains n then throwError "Forbidden executable dependency {root} → {n}"
    for n in required do
      unless g.nodes.contains n do throwError "Missing executable dependency {root} → {n}"
    routes := routes.push (Json.mkObj [("root",toJson root.toString),("nodes",toJson g.nodes.size),
      ("axioms",toJson (g.axioms.map Name.toString)),("required",toJson (required.map Name.toString)),
      ("forbidden",toJson (forbidden.map Name.toString)),("passed",toJson true)])
  IO.FS.writeFile "/private/tmp/CH2ConstructiveCodecs/trace-raw-executable-routes.json" (Json.arr routes).pretty
  logInfo m!"{rows.size} Trace/list/raw owned declarations audited; {routes.size} executable roots/graphs have []"

set_option pp.universes true
#check @Concise.ConstructiveCodecsDraft.decodeTraceProofFuel
#check @Concise.ConstructiveCodecsDraft.decodeTraceChildrenFuel
#check @Concise.ConstructiveCodecsDraft.decodeTraceProof
#check @Concise.ConstructiveCodecsDraft.decodeTraceChildren
#check @Concise.ConstructiveCodecsDraft.decodeTraceProofFuel_eq
#check @Concise.ConstructiveCodecsDraft.decodeTraceChildrenFuel_eq
#check @Concise.ConstructiveCodecsDraft.decodeTraceProof_eq
#check @Concise.ConstructiveCodecsDraft.decodeTraceChildren_eq
#check @Concise.ConstructiveCodecsDraft.checkTraceProofCode
#check @Concise.ConstructiveCodecsDraft.checkTraceProofCode_eq
#check @Concise.ConstructiveCodecsDraft.accepted_exactly

open Drk.Logicality.NativeArithmetic
private def sameTrace (x y : Option TraceProof) : Bool := x.map encodeTraceProof == y.map encodeTraceProof
private def sameChildren (x y : Option (List TraceProof)) : Bool :=
  x.map encodeTraceChildren == y.map encodeTraceChildren
private def base0 : TraceProof := .base (.eq (.refl (.lit 0)))
private def base1 : TraceProof := .base (.eq (.refl (.lit 1)))
private def eq0 : NFormula := .equal (.lit 0) (.lit 0)
#eval sameTrace (Concise.ConstructiveCodecsDraft.decodeTraceProof 0) (some base0)
#eval sameTrace (Concise.ConstructiveCodecsDraft.decodeTraceProof 1) (some (.closedNotLess 0 (.lit 0) (.lit 0)))
#eval sameTrace (Concise.ConstructiveCodecsDraft.decodeTraceProof 2) (some (.conj base0 base0))
#eval sameTrace (Concise.ConstructiveCodecsDraft.decodeTraceProof 3) (some (.disjLeft base0 eq0))
#eval sameTrace (Concise.ConstructiveCodecsDraft.decodeTraceProof 4) (some (.disjRight eq0 base0))
#eval sameTrace (Concise.ConstructiveCodecsDraft.decodeTraceProof 5) (some (.existsIntro 0 0 eq0 base0))
#eval sameTrace (Concise.ConstructiveCodecsDraft.decodeTraceProof 6) (some (.bounded 0 0 (.lit 0) eq0 []))
#eval sameChildren (Concise.ConstructiveCodecsDraft.decodeTraceChildren 0) (some [])
#eval sameChildren (Concise.ConstructiveCodecsDraft.decodeTraceChildren 1) (some [base0])
#eval sameChildren (Concise.ConstructiveCodecsDraft.decodeTraceChildren 2) (some [base0,base0])
#eval (List.range 128).all fun n => sameTrace
  (Concise.ConstructiveCodecsDraft.decodeTraceProof n) (decodeTraceProof n)
#eval (List.range 128).all fun n => sameChildren
  (Concise.ConstructiveCodecsDraft.decodeTraceChildren n) (decodeTraceChildren n)
#eval Concise.ConstructiveCodecsDraft.checkTraceProofCode 0 0
#eval !Concise.ConstructiveCodecsDraft.checkTraceProofCode 0 1
#eval !Concise.ConstructiveCodecsDraft.checkTraceProofCode 7 0
#eval !Concise.ConstructiveCodecsDraft.checkTraceProofCode 6 0
private def row : NFormula := .equal (.ref 0) (.ref 0)
private def goodBounded : TraceProof := .bounded 0 1 (.lit 1) row [base0,base1]
private def badBounded : TraceProof := .bounded 0 1 (.lit 1) row [base0,base0]
#eval Concise.ConstructiveCodecsDraft.checkTraceProofCode (encodeTraceProof goodBounded)
  (encodeNFormula (boundedAt 0 1 (.lit 1) row))
#eval !Concise.ConstructiveCodecsDraft.checkTraceProofCode (encodeTraceProof badBounded)
  (encodeNFormula (boundedAt 0 1 (.lit 1) row))
private def body : NFormula := .equal (.ref 0) (.lit 1)
#eval Concise.ConstructiveCodecsDraft.checkTraceProofCode
  (encodeTraceProof (.existsIntro 0 1 body base1)) (encodeNFormula (.existsReg 0 body))
#eval !Concise.ConstructiveCodecsDraft.checkTraceProofCode
  (encodeTraceProof (.existsIntro 0 1 body base0)) (encodeNFormula (.existsReg 0 body))
#eval (List.range 32).all fun p => (List.range 16).all fun f =>
  Concise.ConstructiveCodecsDraft.checkTraceProofCode p f == checkTraceProofCode p f
#eval (Concise.ConstructiveCodecsDraft.decodeTraceProofFuel 0 0).isNone
#eval (Concise.ConstructiveCodecsDraft.decodeTraceChildrenFuel 0 0).isNone
