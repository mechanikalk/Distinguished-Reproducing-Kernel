import NativeJointScalarReflectionCore
import NativeJointNormalizationInference
import NativeJointComputationInference
import NativeJointRuleUnion

/-! Pure syntax/checking for the combined arithmetic, computational and
normalization rules. No complex model or source Specification is imported. -/
namespace Concise.NativeJointCombinedCore
open NativeJointSyntax NativeJointExtensible

abbrev RuleCode := Sum NativeJointScalarReflectionCore.RuleCode
  (Sum NativeJointNormalizationInference.RuleCode NativeJointComputationInference.RuleCode)

def inferRule : RuleInference RuleCode :=
  NativeJointRuleUnion.infer NativeJointScalarReflectionCore.inferRule
    (NativeJointRuleUnion.infer NativeJointNormalizationInference.inferRule
      NativeJointComputationInference.inferRule)

def check (proof : Proof RuleCode) (formula : Formula) : Bool :=
  NativeJointExtensible.check inferRule proof formula

end Concise.NativeJointCombinedCore
