import Concise.ConstructiveTraceDecoder
import Concise.ConstructiveTraceChecker

/-! Constructive raw numerical checking with the exact inherited formats.
Nested exhaustive option cases decode both arbitrary numeric inputs and run
the previously verified constructive Trace tree checker. The equality bridge
preserves all acceptance and rejection; semantic soundness remains external. -/
namespace Concise.ConstructiveCodecs
open Drk.Logicality.NativeArithmetic

/-- Both raw inputs are decoded before the complete tree verifier runs. -/
def checkTraceProofCode (proofCode formulaCode : Nat) : Bool :=
  match decodeTraceProof proofCode with
  | none => false
  | some p =>
    match decodeNFormula formulaCode with
    | none => false
    | some φ => Concise.ConstructiveTraceChecker.check p φ

/-- Boolean equality on every raw proof code and every claimed formula code. -/
theorem checkTraceProofCode_eq (proofCode formulaCode : Nat) :
    checkTraceProofCode proofCode formulaCode =
      Drk.Logicality.NativeArithmetic.checkTraceProofCode proofCode formulaCode := by
  cases hp : Drk.Logicality.NativeArithmetic.decodeTraceProof proofCode <;>
    cases hf : Drk.Logicality.NativeArithmetic.decodeNFormula formulaCode <;>
    simp only [checkTraceProofCode, decodeTraceProof_eq, decodeNFormula_eq, hp, hf,
      Drk.Logicality.NativeArithmetic.checkTraceProofCode, Concise.ConstructiveTraceChecker.check_eq]

/-- This equivalence includes rejection, since the stronger result above is
Boolean equality, not merely an embedding of generated certificates. -/
theorem accepted_exactly (proofCode formulaCode : Nat) :
    checkTraceProofCode proofCode formulaCode = true ↔
      Drk.Logicality.NativeArithmetic.checkTraceProofCode proofCode formulaCode = true := by
  rw [checkTraceProofCode_eq]

end Concise.ConstructiveCodecs
