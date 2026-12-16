import Lean
import Concise.OptionLeafCore
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    if mod.toString.startsWith "Mathlib" || mod.toString.startsWith "Drk" || (mod.toString.startsWith "Concise" && mod != `Concise.OptionLeafCore) then
      throwError "Unexpected external import {mod}"
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `Concise.OptionLeafCore do continue
    let axs ← collectAxioms name
    unless axs.isEmpty do throwError "Core axiom dependency {name}: {axs}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),("axioms",toJson (axs.map Name.toString))])
  unless rows.size > 0 do throwError "No module-owned declarations"
  IO.FS.writeFile "/private/tmp/CH2ConstructiveIntegration/core-owned.json" (Json.arr rows).pretty
  logInfo m!"Core: {rows.size} module-owned declarations all []"
