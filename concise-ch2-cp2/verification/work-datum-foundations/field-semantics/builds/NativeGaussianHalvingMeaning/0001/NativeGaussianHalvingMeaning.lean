import NativeGaussianGuardedReflection
import NativeDatumPointGeometry
import NativeJointConditionalHalvingCode

/-! The old guarded halving certificate and its exact numeric code acquire
Mathlib-free semantics in the constructed field. Their anisotropy and diagonal
antecedents are discharged here by concrete proofs. This does not alter the
stored conditional formula or claim a new unconditional native certificate. -/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeGaussianHalvingMeaning
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning NativeJointExtensible
open NativeGaussianRational NativeDatumPointGeometry
open NativeJointConditionalHalving

theorem scalar_rules_sound (Index : Type) :
    RuleSound (Index := Index) scalarOps NativeJointScalarReflectionCore.inferRule :=
  NativeGaussianGuardedReflection.rules_sound Index

theorem combined_rules_sound (Index : Type) :
    RuleSound (Index := Index) scalarOps NativeJointCombinedCore.inferRule :=
  NativeJointRuleUnion.sound scalarOps _ _ (scalar_rules_sound Index)
    (NativeJointRuleUnion.sound scalarOps _ _
      (NativeJointNormalizationInference.inferRule_sound scalarOps)
      (NativeJointComputationInference.inferRule_sound scalarOps))

def Halving : Prop :=
  ∃ H : Point → Point,
    (∀ x y, H (pointAdd x y) = pointAdd (H x) (H y)) ∧
    (∀ x, pointAdd (H x) (H x) = x) ∧
    (∀ x, H (quarterTurn.act x) = quarterTurn.act (H x))

def Full : Prop :=
  (∀ x : Point, pointNorm x = zero → x = origin) →
  (one,one) ≠ origin → Halving

def sentenceTyped : TypedFormula [] := (elaborateFormula [] geometricSentence).getD .falsity

theorem sentence_elaborates : elaborateFormula [] geometricSentence = some sentenceTyped := rfl

theorem sentence_meaning : RawHolds (Index := Nat) scalarOps .nil geometricSentence ↔ Full := by
  constructor
  · rintro ⟨p,hp,h⟩
    rw [sentence_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨sentenceTyped,sentence_elaborates,h⟩

/-- Arbitrary accepted proof of the exact existing formula. -/
theorem full_of_accepted (proof : P)
    (h : NativeJointCombinedCore.check proof geometricSentence = true) : Full :=
  sentence_meaning.mp (NativeJointExtensible.check_sound scalarOps
    (combined_rules_sound Nat) proof geometricSentence h)

theorem conditional_from_certificate : Full :=
  full_of_accepted geometricCertificate geometric_accepted

theorem diagonal_nonzero : (one,one) ≠ origin :=
  fun h => zero_ne_one (congrArg Prod.fst h).symm

/-- Both formerly open geometric antecedents are now proved for this carrier. -/
theorem halving_from_certificate : Halving :=
  conditional_from_certificate point_anisotropy diagonal_nonzero

theorem code_rules_sound : RuleSound (Index := Nat) scalarOps
    NativeJointConditionalHalvingCode.inferRule :=
  NativeJointRuleUnion.sound scalarOps _ _ (combined_rules_sound Nat)
    (NativeJointFiniteInference.inferRule_sound scalarOps)

theorem conditional_from_numeric_code : Full := by
  obtain ⟨formula,hf,hv⟩ := NativeJointBooleanProofCodecs.rawCheck_sound
    NativeJointConditionalHalvingCode.codec NativeJointConditionalHalvingCode.inferRule
    scalarOps code_rules_sound NativeJointConditionalHalvingCode.proofCode
    NativeJointConditionalHalvingCode.formulaCode NativeJointConditionalHalvingCode.code_accepted
  rw [NativeJointConditionalHalvingCode.formula_decodes] at hf
  cases Option.some.inj hf
  exact sentence_meaning.mp hv

theorem halving_from_numeric_code : Halving :=
  conditional_from_numeric_code point_anisotropy diagonal_nonzero

end Concise.NativeGaussianHalvingMeaning
