import NativeHyperbolicSectionPairing
import NativeHyperbolicGramRadical

/-! Positive definiteness is obtained by quotienting actual kernel-response
rows; it is not a supplied inner-product or anisotropy assumption. -/
set_option genInjectivity false
namespace Concise.NativeHyperbolicSectionPositive
open NativeGaussianRational (Scalar norm)
open NativeHyperbolicSectionCarrier
open NativeHyperbolicSectionPairing

theorem positive_definite (a : Section) (h : pairing a a=0) : a=zero := by
  induction a using Quotient.inductionOn with
  | h a =>
    have hz := (NativeHyperbolicGramRadical.self_zero_iff_response_zero
      (erase a) (erase_ball a)).mp h
    apply evaluate_injective
    funext z
    exact hz z.val z.property

theorem pairing_self_zero_iff (a : Section) : pairing a a=0 ↔ a=zero :=
  ⟨positive_definite a,fun h => h ▸ pairing_zero_left zero⟩

theorem cauchy_schwarz (a b : Section) :
    norm (pairing a b) ≤ (pairing a a).re*(pairing b b).re :=
  Quotient.inductionOn₂ a b (fun a b => NativeHyperbolicGramRadical.cauchy_schwarz
    (erase a) (erase b) (erase_ball a) (erase_ball b))

theorem evaluation_bound (a : Section) (z : BallPoint) :
    norm (evaluate a z) ≤ (NativeHyperbolicKernelPositive.kernel z.val z.val).re*(pairing a a).re := by
  have h := cauchy_schwarz (coherent z) a
  rw [reproducing,kernel_gram] at h
  exact h

theorem pairing_nondegenerate (a : Section) (h : ∀ b,pairing a b=0) : a=zero :=
  positive_definite a (h a)

end Concise.NativeHyperbolicSectionPositive
