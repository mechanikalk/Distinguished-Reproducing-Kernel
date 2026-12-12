import NativeJointOperatorReflectionMeaning
import NativeJointOperatorFieldBoundary
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/scalar-reconstruction/reflection-audit/probe-imports.json" (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
