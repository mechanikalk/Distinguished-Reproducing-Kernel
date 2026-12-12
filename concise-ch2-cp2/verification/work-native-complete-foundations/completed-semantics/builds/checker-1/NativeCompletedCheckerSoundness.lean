import NativePositiveMeaning
import NativeCompletedGuardedReflection
import NativeCompletedDatumBridge
import NativeCauchyScalarPositive

/-! Both soundness requirements of the positive rules are proved for the concrete
constructed Cauchy quotient field. No scalar law is assumed. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedCheckerSoundness
open NativeJointTypedMeaning
open NativeCauchyScalars NativePositiveMeaning
abbrev Scalar := CompletedScalar

def ops : ScalarOps Scalar := NativeCompletedDatumBridge.scalarOps

theorem ops_eq : ops = NativeCompletedReflectionMeaning.operatorOps NativeCompletedScalarAlgebra.inverse := rfl

theorem numeralValue_eq (n : Nat) : numeralValue ops n = (n : Scalar) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change add (numeralValue ops (n + 1)) one = natValue (n + 1 + 1)
      rw [ih, natValue_succ]
      rfl

def laws : Laws ops where
  normSumZero := NativeCauchyScalarPositive.anisotropy
  positiveNumeral := by
    intro n hn
    rw [numeralValue_eq]
    exact cast_nat_ne_zero hn

theorem old_rules_sound (Index : Type) :
    NativeJointExtensible.RuleSound (Index := Index) ops NativePositiveCore.oldInfer :=
  NativeJointRuleUnion.sound ops _ _
    (NativeJointRuleUnion.sound ops _ _ (NativeCompletedGuardedReflection.rules_sound Index)
      (NativeJointRuleUnion.sound ops _ _
        (NativeJointNormalizationInference.inferRule_sound ops)
        (NativeJointComputationInference.inferRule_sound ops)))
    (NativeJointFiniteInference.inferRule_sound ops)

theorem rules_sound (Index : Type) :
    NativeJointExtensible.RuleSound (Index := Index) ops NativePositiveCore.extendedInfer :=
  NativePositiveMeaning.extended_sound ops laws (old_rules_sound Index)

end Concise.NativeCompletedCheckerSoundness
