import NativeScalarOperatorRing
import NativeScalarPolynomialMeaning
import NativeScalarEqualityMeaning
import NativeScalarReflectionMeaning
import NativeScalarGuardFreeMeaning
import NativeScalarProofRestriction
import NativeScalarJointGuardFree
import NativeScalarJointMeaning
import Lean
open Lean Elab Command in
run_cmd do
  let some out ← IO.getEnv "NATIVEJOINT_AUDIT_DIR" | throwError "Output required"
  let env ← getEnv
  IO.FS.writeFile (System.FilePath.mk out / "probe-imports.json") (Json.pretty <| toJson (env.header.moduleNames.map Name.toString))
