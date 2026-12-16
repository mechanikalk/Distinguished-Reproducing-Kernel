import NativeSectionCauchyQuotient
import NativeCauchyScalarComplete

/-! Definiteness and the actual scalar limit interpretation of evaluation and
pairing. The section quotient itself is not here asserted uniformly complete. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCauchy
open NativeGaussianRational (Scalar norm ofRat)
open NativeHyperbolicSectionCarrier (Section BallPoint)

theorem positive_definite (a : CompletedSection)
    (h : pairing a a=NativeCauchyScalars.zero) : a=zero := by
  revert h
  refine Quotient.inductionOn a ?_
  intro a h
  have heq := (NativeCauchyScalars.ofSequence_eq_iff
    (pairingSequence a a) (NativeCauchyScalars.sequenceConstant 0)).mp h
  apply (ofSequence_eq_iff a (sequenceConstant NativeHyperbolicSectionCarrier.zero)).mpr
  intro epsilon he
  obtain ⟨N,hN⟩ := heq (epsilon*epsilon) (Rat.mul_pos he he)
  refine ⟨N,fun n hn => ?_⟩
  have ht := hN n hn
  change norm (NativeHyperbolicSectionPairing.pairing (a.values n) (a.values n)-0)<epsilon*epsilon at ht
  rw [show NativeHyperbolicSectionPairing.pairing (a.values n) (a.values n)-0=
    NativeHyperbolicSectionPairing.pairing (a.values n) (a.values n) by grind,
    pairing_self,NativeHyperbolicRemainderBounds.norm_ofRat] at ht
  change energy (diff (a.values n) NativeHyperbolicSectionCarrier.zero)<epsilon
  rw [diff_zero]
  have hn0 := energy_nonneg (a.values n)
  by_cases hsmall : energy (a.values n)<epsilon
  · exact hsmall
  · have hlow : 0≤energy (a.values n)-epsilon := by grind only
    have hhigh : 0≤energy (a.values n)+epsilon := by grind only
    have hprod := Rat.mul_nonneg hlow hhigh
    simp only [Rat.pow_succ,Rat.pow_zero] at ht
    grind only

theorem pairing_zero_left (a : CompletedSection) : pairing zero a=NativeCauchyScalars.zero := by
  refine Quotient.inductionOn a ?_
  intro a
  apply NativeCauchyScalars.ofSequence_eq_of_values_eq
  funext n
  exact NativeHyperbolicSectionPairing.pairing_zero_left _

theorem pairing_self_zero_iff (a : CompletedSection) :
    pairing a a=NativeCauchyScalars.zero ↔ a=zero :=
  ⟨positive_definite a,fun h => h ▸ pairing_zero_left zero⟩

theorem evaluation_converges (a : Sequence) (z : BallPoint) :
    NativeCauchyScalarCompleteness.Converges
      (fun n => NativeCauchyScalars.embed (NativeHyperbolicSectionCarrier.evaluate (a.values n) z))
      (evaluate (ofSequence a) z) :=
  NativeCauchyScalarCompleteness.representative_converges (evaluationSequence a z)

theorem pairing_converges (a b : Sequence) :
    NativeCauchyScalarCompleteness.Converges
      (fun n => NativeCauchyScalars.embed (NativeHyperbolicSectionPairing.pairing (a.values n) (b.values n)))
      (pairing (ofSequence a) (ofSequence b)) :=
  NativeCauchyScalarCompleteness.representative_converges (pairingSequence a b)

end Concise.NativeSectionCauchy
