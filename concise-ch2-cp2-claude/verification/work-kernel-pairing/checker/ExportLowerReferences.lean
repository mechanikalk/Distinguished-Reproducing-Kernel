import Lean
import Concise
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Lean Elab Command

private def declarationKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

run_cmd do
  unless Lean.versionString == "4.29.1" && Lean.githash == "f72c35b3f637c8c6571d353742168ab66cc22c00" do
    throwError "Unexpected toolchain"
  let env ← getEnv
  let localModule (m : Name) := m.toString == "Concise" || m.toString.startsWith "Concise." ||
    m.toString == "Drk" || m.toString.startsWith "Drk."
  let mut rows : Array Json := #[]
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[idx]!
    unless localModule moduleName do continue
    let refs (e : Expr) := e.getUsedConstants.filterMap fun n => do
      let i ← env.getModuleIdxFor? n
      if localModule env.header.moduleNames[i]! then some n.toString else none
    let value := info.value? (allowOpaque := true)
    rows := rows.push <| Json.mkObj [("name",toJson name.toString),
      ("module",toJson moduleName.toString),("kind",toJson (declarationKind info)),
      ("body_available",toJson value.isSome),("type_references",toJson (refs info.type)),
      ("body_references",toJson ((value.map refs).getD #[]))]
  let directory : System.FilePath := "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-kernel-pairing/checker"
  liftIO <| IO.FS.writeFile (directory / "lower-local-references-raw.json") (Json.arr rows).pretty
  liftIO <| IO.FS.writeFile (directory / "lower-imported-modules.json")
    (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
  logInfo m!"Exported {rows.size} complete project-local declaration rows; no axiom queries performed"
