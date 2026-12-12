import Lean
import Drk.Papers.Logicality

/-! Audit tooling only; not imported by the Logicality library.
Traverse checked declaration types and bodies (including opaque bodies), through
external declarations as well as project declarations. Record theorem binders
separately: an axiom list alone cannot establish the absence of hypotheses.
Run from the v2 project root with `lake env lean`.
-/

open Lean Meta Elab Command

namespace LogicalityDependencyAudit

def roots : Array Name := #[
  `Drk.Logicality.NativeArithmetic.number_substituteNFormula,
  `Drk.Logicality.NativeArithmetic.inferNProof_sound_number,
  `Drk.Logicality.NativeArithmetic.checkNProof_sound,
  `Drk.Logicality.NativeArithmetic.number_formulaSubstitutionTraceFormula,
  `Drk.Logicality.NativeArithmetic.number_uniformNProofTraceFormula,
  `Drk.Logicality.NativeArithmetic.number_godelNFormula_iff,
  `Drk.Logicality.NativeArithmetic.godelNFormula_unprovable,
  `Drk.Logicality.NativeArithmetic.godelNFormula_true,
  `Drk.Logicality.NativeArithmetic.godelNFormula_neg_unprovable,
  `Drk.Logicality.NativeArithmetic.godelNFormula_closed,
  `Drk.Logicality.NativeArithmetic.godelWitness_reproduction,
  `Drk.Logicality.NativeArithmetic.godelWitness_history,
  `Drk.Logicality.NativeArithmetic.godelWitness_four_returns,
  `Drk.Logicality.NativeArithmetic.storedGodelWitness_event_iff]

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .inductInfo _ => "inductive"

structure Graph where
  visited : NameSet := {}
  nodes : Array Json := #[]

partial def collect (env : Environment) (n : Name) : StateM Graph Unit := do
  unless (← get).visited.contains n do
    modify fun s => { s with visited := s.visited.insert n }
    match env.find? n with
    | none =>
      modify fun s => { s with nodes := s.nodes.push (Json.mkObj
        [("name", toJson n.toString), ("kind", toJson "missing")]) }
    | some ci =>
      let typeDeps := ci.type.getUsedConstants
      let bodyDeps := (ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]
      let deps := ci.getUsedConstantsAsSet.toArray
      let modName := match env.getModuleIdxFor? n with
        | some i => env.header.moduleNames[i]!
        | none => env.mainModule
      modify fun s => { s with nodes := s.nodes.push (Json.mkObj
        [("name", toJson n.toString), ("kind", toJson (kind ci)),
         ("module", toJson modName.toString),
         ("type_references", toJson (typeDeps.map Name.toString)),
         ("body_references", toJson (bodyDeps.map Name.toString)),
         ("dependencies", toJson (deps.map Name.toString))]) }
      deps.forM (collect env)

def describe (n : Name) : MetaM Json := do
  let ci ← getConstInfo n
  let typeText := (← ppExpr ci.type).pretty
  -- Preserve the stated conclusion: reducing `Not P` would incorrectly report
  -- its proof-by-contradiction argument as an additional theorem premise.
  forallTelescope ci.type fun xs conclusion => do
    let mut binders := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty ← inferType x
      binders := binders.push <| Json.mkObj
        [("name", toJson d.userName.toString),
         ("type", toJson (← ppExpr ty).pretty),
         ("proposition", toJson (← isProp ty))]
    return Json.mkObj [("name", toJson n.toString),
      ("type", toJson typeText), ("binders", Json.arr binders),
      ("conclusion", toJson (← ppExpr conclusion).pretty)]

end LogicalityDependencyAudit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option format.width 120

run_elab do
  let env ← getEnv
  let (_, graph) := (LogicalityDependencyAudit.roots.forM
    (LogicalityDependencyAudit.collect env)).run {}
  let descriptions ← LogicalityDependencyAudit.roots.mapM fun n => LogicalityDependencyAudit.describe n
  let report := Json.mkObj [
    ("roots", toJson (LogicalityDependencyAudit.roots.map Name.toString)),
    ("declarations", Json.arr descriptions), ("graph", Json.arr graph.nodes)]
  let path := "papers/logicality/verification/quantified-compiled-dependencies.json"
  IO.FS.writeFile path (report.compress ++ "\n")
  logInfo m!"Exported {descriptions.size} theorem types and {graph.nodes.size} checked dependencies."
