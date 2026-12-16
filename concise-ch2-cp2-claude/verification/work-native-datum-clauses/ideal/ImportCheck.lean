import NativeIdealCore
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.header.moduleNames.map Name.toString
  unless names.all (fun s => !s.startsWith "Mathlib" &&
      (!s.startsWith "Concise." || s == "Concise.NativeGeometryCore")) do
    throwError "Core imports unexpected mathematical modules"
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-datum-clauses/ideal/core-imports.json" (toJson names).pretty
  logInfo "Core import boundary passed: Init, Lean audit tools, and NativeGeometryCore only"
