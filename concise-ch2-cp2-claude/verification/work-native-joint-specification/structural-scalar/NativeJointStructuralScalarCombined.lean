import NativeJointStructuralScalarCorrect
import NativeJointCombinedCore
import NativeJointFiniteInference
import NativeJointStructuralCheckerCorrect

set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeJointStructuralScalarCombined
open NativeJointSyntax NativeJointElaboration NativeJointExtensible

abbrev RuleCode := Sum NativeJointCombinedCore.RuleCode NativeJointFiniteInference.RuleCode

def combinedInfer : RuleInference NativeJointCombinedCore.RuleCode :=
  NativeJointRuleUnion.infer NativeJointStructuralScalarCore.inferRule
    (NativeJointRuleUnion.infer NativeJointNormalizationInference.inferRule
      NativeJointComputationInference.inferRule)

def inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer combinedInfer NativeJointFiniteInference.inferRule

abbrev originalInfer : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointCombinedCore.inferRule NativeJointFiniteInference.inferRule

theorem combinedInfer_eq (Γ : List Ty) (Δ : List (TypedFormula Γ))
    (code : NativeJointCombinedCore.RuleCode) :
    combinedInfer Γ Δ code = NativeJointCombinedCore.inferRule Γ Δ code := by
  cases code with
  | inl code => exact NativeJointStructuralScalarCore.inferRule_eq Γ Δ code
  | inr code => rfl

theorem inferRule_eq (Γ : List Ty) (Δ : List (TypedFormula Γ)) (code : RuleCode) :
    inferRule Γ Δ code = originalInfer Γ Δ code := by
  cases code with
  | inl code => exact combinedInfer_eq Γ Δ code
  | inr code => rfl

theorem inferRule_function_eq : inferRule = originalInfer :=
  funext fun Γ => funext fun Δ => funext (inferRule_eq Γ Δ)

theorem structural_check_eq (proof : Proof RuleCode) (formula : Formula) :
    NativeJointStructuralChecker.check inferRule proof formula =
      NativeJointStructuralChecker.check originalInfer proof formula := by
  rw [inferRule_function_eq]

theorem boolean_check_eq (proof : Proof RuleCode) (formula : Formula) :
    NativeJointStructuralChecker.check inferRule proof formula =
      NativeJointBooleanChecker.check originalInfer proof formula := by
  rw [structural_check_eq, NativeJointStructuralChecker.check_eq_boolean]

end Concise.NativeJointStructuralScalarCombined
