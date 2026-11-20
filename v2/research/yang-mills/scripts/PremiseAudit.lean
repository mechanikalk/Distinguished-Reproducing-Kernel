import YangMills
import Drk.Papers.NoFreeParameters.ConstructedCandidateExclusion
import HilbertPolya.CompletedReadoutBridge
import HilbertPolya.CompactReturnSpectrum
import Lean

/-!
Audit tooling, not a mathematical premise. Read checked declaration types and
proof terms, including opaque bodies, and export their entire constant graph.
The Python verifier selects the project part only AFTER traversing the full
graph. An imported module is not the same thing as a used proof dependency.
-/

open Lean Meta Elab Command

namespace PremiseAudit

def moduleName (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.modules[i.toNat]!.module
  | none => env.mainModule

def inModule (namespaceRoot : String) (m : Name) : Bool :=
  m.toString == namespaceRoot || m.toString.startsWith (namespaceRoot ++ ".")

def isProject (env : Environment) (n : Name) : Bool :=
  ["YangMills", "HilbertPolya", "Drk"].any fun p => inModule p (moduleName env n)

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
    match env.checked.get.find? n with
    | none =>
      modify fun s => { s with nodes := s.nodes.push (Json.mkObj
        [("name", toJson n.toString), ("kind", toJson "missing")]) }
    | some ci =>
      let deps := ci.getUsedConstantsAsSet.toArray
      modify fun s => { s with nodes := s.nodes.push (Json.mkObj
        [("name", toJson n.toString), ("kind", toJson (kind ci)),
         ("project", toJson (isProject env n)),
         ("module", toJson (moduleName env n).toString),
         ("dependencies", toJson (deps.map Name.toString))]) }
      deps.forM (collect env)

def describe (n : Name) : MetaM Json := do
  let ci ← getConstInfo n
  let typeText := (← ppExpr ci.type).pretty
  forallTelescopeReducing ci.type fun xs conclusion => do
    let mut binders := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let ty ← inferType x
      let head := (← whnf ty).getAppFn
      let mut fields := #[]
      if let .const sn _ := head then
        if let some si := getStructureInfo? (← getEnv) sn then
          for f in si.fieldInfo do
            let fi ← getConstInfo f.projFn
            fields := fields.push <| Json.mkObj
              [("name", toJson f.projFn.toString),
               ("type", toJson (← ppExpr fi.type).pretty)]
      binders := binders.push <| Json.mkObj
        [("name", toJson d.userName.toString),
         ("type", toJson (← ppExpr ty).pretty),
         ("proposition", toJson (← isProp ty)),
         ("binder_info", toJson (reprStr d.binderInfo)),
         ("structure_fields", Json.arr fields)]
    return Json.mkObj [("name", toJson n.toString),
      ("type", toJson typeText), ("kernel_type", toJson (reprStr ci.type)),
      ("binders", Json.arr binders),
      ("conclusion", toJson (← ppExpr conclusion).pretty)]

end PremiseAudit

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option pp.fullNames true
set_option format.width 120

run_elab do
  let text ← IO.FS.readFile "checks/All.lean"
  let roots := text.splitOn "\n" |>.filterMap fun line =>
    if line.startsWith "#print axioms " then
      some ((line.drop 14).toString.trimAscii.toString.toName)
    else none
  let env ← getEnv
  let localDecls := env.constants.toList.filterMap fun (n, ci) =>
    if PremiseAudit.inModule "YangMills" (PremiseAudit.moduleName env n)
      then some (n, ci) else none
  let allRoots := roots ++ localDecls.map Prod.fst
  let (_, graph) := (allRoots.forM (PremiseAudit.collect env)).run {}
  let descriptions ← roots.toArray.mapM fun n => PremiseAudit.describe n
  let declarations := localDecls.filterMap fun (n, ci) =>
    if (match ci with | .thmInfo _ => true | _ => false)
      then some n.toString else none
  let projectAxioms := env.constants.toList.filterMap fun (n, ci) =>
    if PremiseAudit.isProject env n && (match ci with | .axiomInfo _ => true | _ => false)
      then some n.toString else none
  let report := Json.mkObj [
    ("roots", toJson (roots.map Name.toString)),
    ("yang_mills_theorems", toJson declarations),
    ("yang_mills_declarations", toJson (localDecls.map fun (n, _) => n.toString)),
    ("loaded_project_axioms", toJson projectAxioms),
    ("yang_mills_modules", toJson (env.header.moduleNames.filter
      (PremiseAudit.inModule "YangMills") |>.map Name.toString)),
    ("declarations", Json.arr descriptions),
    ("graph", Json.arr graph.nodes)]
  IO.FS.createDirAll "tmp"
  IO.FS.writeFile "tmp/premise-graph.json" (report.compress ++ "\n")
  logInfo m!"Exported {roots.length} theorem types and {graph.nodes.size} checked dependencies."
