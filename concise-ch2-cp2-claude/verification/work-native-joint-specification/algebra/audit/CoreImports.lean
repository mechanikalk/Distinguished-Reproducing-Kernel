import NativeJointScalarReflectionChecks
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames.map Name.toString
  unless names.all (fun n => !n.startsWith "Mathlib" && !n.startsWith "Drk") do
    throwError "Unexpected geometry or Mathlib import"
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/algebra/audit/core-import-modules.json" (Json.pretty <| toJson names)
  logInfo m!"Core and kernel-test import graph contains no Mathlib or Drk modules ({names.size} total including Lean audit tooling)"
