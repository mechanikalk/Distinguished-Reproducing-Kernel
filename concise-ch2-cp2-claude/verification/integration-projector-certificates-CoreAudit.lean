import Lean
import Concise.ProjectorCertificateCore
set_option maxHeartbeats 0
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for mod in env.header.moduleNames do
    if mod.toString.startsWith "Mathlib" then throwError "Unexpected Mathlib import: {mod}"
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx]! == `Concise.ProjectorCertificateCore do continue
    let axioms ← collectAxioms name
    unless axioms.isEmpty do throwError "Core axiom leak {name}: {axioms}"
    rows := rows.push (Json.mkObj [("name",toJson name.toString),
      ("kind",toJson (match info with | .thmInfo _ => "theorem" | _ => "other")),
      ("axioms",toJson (axioms.map Name.toString))])
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificateIntegration/core-owned-axioms.json" (Json.arr rows).pretty
  IO.FS.writeFile "/private/tmp/CH2ProjectorCertificateIntegration/core-imports.json"
    (toJson (env.header.moduleNames.map Name.toString)).pretty
  logInfo m!"Core passed {rows.size} owned declarations, all axiom-free; no Mathlib imports"
