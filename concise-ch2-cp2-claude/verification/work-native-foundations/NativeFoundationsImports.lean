import NativeFoundations
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := env.header.moduleNames.map Name.toString
  unless modules.all (fun n => !(n.startsWith "Mathlib" || n.startsWith "Drk")) do
    throwError "Unexpected Mathlib or Drk import in the foundation entry point"
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-foundations/entrypoint-imports.json"
    (Json.pretty <| Json.mkObj [("status", toJson "passed"), ("actual_imports", toJson modules)])
  logInfo m!"Foundation entry point: {modules.size} imports, none from Mathlib or Drk"
