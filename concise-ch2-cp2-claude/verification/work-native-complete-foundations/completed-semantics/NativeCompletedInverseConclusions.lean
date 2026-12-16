import NativeInverseCodes
import NativeCompletedPositiveConclusions

/-! Exact inverse laws and uniqueness interpreted from the unchanged old
combined checker codes. Explicit nonzero guards remain in the propositions. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
namespace Concise.NativeCompletedInverseConclusions
open NativeJointElaboration NativeJointTypedMeaning NativeJointSyntax
open NativeCauchyScalars
abbrev Scalar := CompletedScalar
abbrev inv := NativeCauchyScalarInverse.inverse
open NativeCompletedCheckerSoundness (ops)
open NativeInverseCertificates NativeInverseCodes

def InverseLaws : Prop := ∀ a : Scalar, a ≠ zero →
  mul a (inv a) = one ∧ mul (inv a) a = one

def UniqueInverse : Prop := ∀ a b : Scalar, a ≠ zero → mul a b = one → b = inv a

def inverseTyped : TypedFormula [] := (elaborateFormula [] inverseSentence).getD .falsity
def uniqueTyped : TypedFormula [] := (elaborateFormula [] uniqueSentence).getD .falsity

theorem inverse_elaborates : elaborateFormula [] inverseSentence = some inverseTyped := rfl
theorem unique_elaborates : elaborateFormula [] uniqueSentence = some uniqueTyped := rfl

theorem inverse_meaning : RawHolds (Index := Nat) ops .nil inverseSentence ↔ InverseLaws := by
  constructor
  · rintro ⟨p,hp,h⟩
    rw [inverse_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨inverseTyped,inverse_elaborates,h⟩

theorem unique_meaning : RawHolds (Index := Nat) ops .nil uniqueSentence ↔ UniqueInverse := by
  constructor
  · rintro ⟨p,hp,h⟩
    rw [unique_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨uniqueTyped,unique_elaborates,h⟩

theorem combined_sound (Index : Type) : NativeJointExtensible.RuleSound (Index := Index) ops
    NativeJointCombinedCore.inferRule := by
  intro Γ Δ code p h ρ hΔ
  exact NativeCompletedCheckerSoundness.old_rules_sound Index Γ Δ (.inl code) p h ρ hΔ

/-- Arbitrary accepted code in the prior combined calculus, not a fixed theorem lookup. -/
theorem of_old_code (proofCode : Nat) (formula : Formula)
    (h : oldCheckCode proofCode (NativeJointCodecs.encodeFormula formula) = true) :
    RawHolds (Index := Nat) ops .nil formula := by
  obtain ⟨f,hf,hv⟩ := NativeJointBooleanProofCodecs.rawCheck_sound oldCodec
    NativeJointCombinedCore.inferRule ops (combined_sound Nat) proofCode _ h
  rw [NativeJointCodecs.decodeFormula_encode] at hf
  cases Option.some.inj hf
  exact hv

theorem inverse_from_old_code : InverseLaws :=
  inverse_meaning.mp (of_old_code oldInverseProofCode inverseSentence old_inverse_code_accepted)

theorem uniqueness_from_old_code : UniqueInverse :=
  unique_meaning.mp (of_old_code oldUniqueProofCode uniqueSentence old_unique_code_accepted)

theorem inverse_from_positive_code : InverseLaws :=
  inverse_meaning.mp (NativeCompletedPositiveConclusions.of_code inverseProofCode inverseSentence
    inverse_code_accepted)

theorem uniqueness_from_positive_code : UniqueInverse :=
  unique_meaning.mp (NativeCompletedPositiveConclusions.of_code uniqueProofCode uniqueSentence
    unique_code_accepted)

end Concise.NativeCompletedInverseConclusions
