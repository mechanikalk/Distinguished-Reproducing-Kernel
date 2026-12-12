import NativeJointExtensibleChecker

/-! A disjoint union combines separately proved model rule systems. -/
namespace Concise.NativeJointRuleUnion
open NativeJointExtensible NativeJointTypedMeaning

def infer (left : RuleInference A) (right : RuleInference B) : RuleInference (Sum A B) :=
  fun Γ Δ code => match code with
    | .inl c => left Γ Δ c
    | .inr c => right Γ Δ c

theorem sound (ops : ScalarOps Scalar) (left : RuleInference A) (right : RuleInference B)
    (hl : RuleSound (Index := Index) ops left) (hr : RuleSound (Index := Index) ops right) :
    RuleSound (Index := Index) ops (infer left right) := by
  intro Γ Δ code p hi ρ h
  cases code with
  | inl c => exact hl Γ Δ c p hi ρ h
  | inr c => exact hr Γ Δ c p hi ρ h

end Concise.NativeJointRuleUnion
