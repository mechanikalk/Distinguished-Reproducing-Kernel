import NativePositiveCodecs
import NativeCompletedCheckerSoundness

/-! Exact semantic consequences of the new accepted numeric certificates in the
constructed field. Anisotropy and halving are unconditionally certified here;
this makes no claim that their codes pass the prior unchanged calculus. -/
noncomputable section
set_option genInjectivity false
set_option backward.match.sparseCases false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Concise.NativeCompletedPositiveConclusions
open NativeJointSyntax NativeJointElaboration NativeJointTypedMeaning
open NativePositiveCore NativePositiveCodecs NativePositiveCertificates
open NativeCompletedCheckerSoundness (ops)
open NativeCauchyScalars
abbrev Scalar := CompletedScalar

abbrev Point := Scalar × Scalar
def pointAdd (x y : Point) : Point := (add x.1 y.1, add x.2 y.2)
def companion (x : Point) : Point := (neg (mul one (star x.2)), mul one (star x.1))
def Anisotropy : Prop := ∀ x : Point,
  add (mul (star x.1) x.1) (mul (star x.2) x.2) = zero → x = (zero,zero)
def Halving : Prop := ∃ H : Point → Point,
  (∀ x y, H (pointAdd x y) = pointAdd (H x) (H y)) ∧
  (∀ x, pointAdd (H x) (H x) = x) ∧
  (∀ x, H (companion x) = companion (H x))

def anisotropyTyped : TypedFormula [] := (elaborateFormula [] anisotropySentence).getD .falsity
def halvingTyped : TypedFormula [] := (elaborateFormula [] halvingSentence).getD .falsity

theorem anisotropy_elaborates : elaborateFormula [] anisotropySentence = some anisotropyTyped := rfl
theorem halving_elaborates : elaborateFormula [] halvingSentence = some halvingTyped := rfl

theorem anisotropy_meaning : RawHolds (Index := Nat) ops .nil anisotropySentence ↔ Anisotropy := by
  constructor
  · rintro ⟨p,hp,h⟩
    rw [anisotropy_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨anisotropyTyped,anisotropy_elaborates,h⟩

theorem halving_meaning : RawHolds (Index := Nat) ops .nil halvingSentence ↔ Halving := by
  constructor
  · rintro ⟨p,hp,h⟩
    rw [halving_elaborates] at hp
    cases hp
    exact h
  · intro h
    exact ⟨halvingTyped,halving_elaborates,h⟩

/-- Arbitrary accepted exact-code boundary, with all model laws discharged. -/
theorem of_code (proofCode : Nat) (formula : Formula)
    (h : checkCode proofCode (NativeJointCodecs.encodeFormula formula) = true) :
    RawHolds (Index := Nat) ops .nil formula := by
  obtain ⟨f,hf,hv⟩ := NativeJointBooleanProofCodecs.rawCheck_sound codec extendedInfer ops
    (NativeCompletedCheckerSoundness.rules_sound Nat) proofCode _ h
  rw [NativeJointCodecs.decodeFormula_encode] at hf
  cases Option.some.inj hf
  exact hv

theorem anisotropy_from_code : Anisotropy :=
  anisotropy_meaning.mp (of_code anisotropyProofCode anisotropySentence anisotropy_code_accepted)

theorem halving_from_code : Halving :=
  halving_meaning.mp (of_code halvingProofCode halvingSentence halving_code_accepted)

end Concise.NativeCompletedPositiveConclusions
