import NativeJointBooleanChecker
set_option maxHeartbeats 0
namespace Concise.NativeJointBooleanChecker
open NativeJointSyntax NativeJointElaboration NativeJointExtensible
example (inferRule : RuleInference RuleCode) (Γ : List Ty) (Δ : List (TypedFormula Γ))
    (p : TypedFormula Γ) (code : RuleCode) :
    (NativeJointExtensible.checkTyped inferRule Γ Δ p (.rule code)).isSome =
      checkTyped inferRule Γ Δ p (.rule code) := by
  simp only [NativeJointExtensible.checkTyped, checkTyped]
  split
  · simp_all [provided]
  · simp_all [provided, NativeJointExtensible.castProof]
end Concise.NativeJointBooleanChecker
