import Lean
import Concise
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let localModule (name : Name) :=
    name.toString == "Concise" || name.toString.startsWith "Concise." ||
      name.toString == "Drk" || name.toString.startsWith "Drk."
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!
    unless localModule modName do continue
    let deps (e : Expr) := e.getUsedConstants.filterMap fun n => do
      let i ← env.getModuleIdxFor? n
      if localModule env.header.moduleNames[i]! then some n.toString else none
    let body := info.value? (allowOpaque := true)
    let bodyDeps := match body with
      | some value => deps value
      | none => #[]
    rows := rows.push (Json.mkObj [
      ("name", toJson name.toString), ("module", toJson modName.toString),
      ("type_references", toJson (deps info.type)), ("body_references", toJson bodyDeps)])
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-calibration-bisector/main-preflight.json" (Json.pretty (toJson rows))
  logInfo m!"Exported {rows.size} local declaration reference rows; no axiom audit claimed"
