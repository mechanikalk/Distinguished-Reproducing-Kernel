import NativeJointComplexRules
import NativeJointCompanionCertificateMeaning

/-! The checked closed companion certificate specialized to the actual explicit
complex interpretation. Complex scalars remain the model substrate. -/
noncomputable section
namespace Concise.NativeJointCompanionCertificateComplex
open NativeJointSentenceMeaning NativeJointCompanionCertificateMeaning
universe u

theorem lifted_full : FullCompanion (Scalar := LiftedScalar.{u}) complexOps :=
  full complexOps NativeJointComplexRules.interpretation

theorem complex_full (u : ℂ × ℂ) (delta : ℂ)
    (hu : star u.1 * u.1 + star u.2 * u.2 = 1) :
    ∃ mu : ℂ × ℂ,
      (star u.1 * mu.1 + star u.2 * mu.2 = 0 ∧ u.1 * mu.2 + -(u.2 * mu.1) = delta) ∧
      ∀ nu : ℂ × ℂ,
        (star u.1 * nu.1 + star u.2 * nu.2 = 0 ∧ u.1 * nu.2 + -(u.2 * nu.1) = delta) →
        nu = mu := by
  have hunit : (⟨star u.1 * u.1 + star u.2 * u.2⟩ : LiftedScalar.{0}) = ⟨1⟩ :=
    ULift.ext _ _ hu
  obtain ⟨mu, hmu, huniq⟩ := lifted_full.{0} (ULift.up u.1, ULift.up u.2) (ULift.up delta) hunit
  refine ⟨(mu.1.down, mu.2.down), ?_, ?_⟩
  · exact ⟨congrArg ULift.down hmu.1, congrArg ULift.down hmu.2⟩
  · intro nu hnu
    have hc : Companion complexOps (ULift.up u.1, ULift.up u.2) (ULift.up delta)
        (ULift.up nu.1, ULift.up nu.2) :=
      ⟨ULift.ext _ _ hnu.1, ULift.ext _ _ hnu.2⟩
    have he := huniq (ULift.up nu.1, ULift.up nu.2) hc
    exact congrArg (fun p : LiftedScalar.{0} × LiftedScalar.{0} => (p.1.down, p.2.down)) he

end Concise.NativeJointCompanionCertificateComplex
