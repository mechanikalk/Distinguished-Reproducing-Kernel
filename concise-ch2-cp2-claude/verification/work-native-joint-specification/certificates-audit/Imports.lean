import NativeJointCompanionCertificateComplex
import NativeJointCompanionCertificateChecks
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  IO.FS.writeFile "/Users/socrates/projects/physics/fpl/concise-ch2-cp2/verification/work-native-joint-specification/certificates-audit/probe-imported-modules.json" (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
