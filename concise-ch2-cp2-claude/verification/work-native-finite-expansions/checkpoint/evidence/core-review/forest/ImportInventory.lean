import NativeAdjointKernelCore
import NativeFiniteSumCore
import NativeFiniteSumCodecs
import NativeExpansionCore
import Lean
open Lean Elab Command in
run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected Lean version"
  let env ← getEnv
  let modules : Array Name := #[`NativeAdjointKernelCore, `NativeFiniteSumCore,
    `NativeFiniteSumCodecs, `NativeExpansionCore]
  let imports := env.header.moduleNames.map Name.toString
  unless !imports.any (fun n => n.startsWith "Mathlib" || n.startsWith "Drk") do
    throwError "Forbidden external library imported"
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.header.moduleNames[idx]!
    unless modules.contains module do continue
    let kind := match info with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient" | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor" | .inductInfo _ => "inductive"
    rows := rows.push <| Json.mkObj [("name", toJson name.toString),
      ("module", toJson module.toString), ("kind", toJson kind)]
  unless rows.size == 63 do throwError "Unexpected four-core owner count: {rows.size}"
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-finite-expansions/core-review"
  IO.FS.writeFile (directory / "restricted-imported-modules.json") (toJson imports).pretty
  IO.FS.writeFile (directory / "restricted-owned-inventory.json") (Json.arr rows).pretty
  logInfo m!"Imported {imports.size} standard-library/local-core modules; 63 core owners; no Mathlib or Drk."
