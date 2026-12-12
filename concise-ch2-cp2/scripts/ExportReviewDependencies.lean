import Lean
import Drk

/-! Read-only proof-environment audit for the review role index.
This exports actual constant references from compiled declaration types and
bodies. Importing a module alone is not counted as a use of its theorems.
The export path may be overridden by DRK_REVIEW_DEPENDENCIES. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!
    unless modName.toString.startsWith "Drk" do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun n => do
      let i ← env.getModuleIdxFor? n
      if env.header.moduleNames[i]!.toString.startsWith "Drk" then
        some n.toString
      else none
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | .quotInfo _ => "quotient"
    let bodyDeps := match info.value? (allowOpaque := true) with
      | some v => deps v
      | none => #[]
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson modName.toString),
      ("kind", toJson kind), ("type_references", toJson (deps info.type)),
      ("body_references", toJson bodyDeps)])
  let path := (← IO.getEnv "DRK_REVIEW_DEPENDENCIES").getD "docs/lean-review-compiled-dependencies.json"
  IO.FS.writeFile path (Json.pretty (toJson rows))
  logInfo m!"Exported {rows.size} compiled local declarations to {path}"
