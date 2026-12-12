import NativeHyperbolicSectionPositive
import NativeCauchyScalarQuotient

/-! Rational energy estimates derived from the actual finite native section
pairing. No norm, continuity, or positivity law is a new premise. -/
set_option genInjectivity false
set_option maxHeartbeats 0
namespace Concise.NativeSectionCauchy
open NativeGaussianRational (Scalar norm ofRat)
open NativeHyperbolicSectionCarrier (Section BallPoint)
open NativeHyperbolicSectionPairing (pairing)

def diff (a b : Section) : Section := NativeHyperbolicSectionCarrier.add a
  (NativeHyperbolicSectionCarrier.neg b)

def energy (a : Section) : Rat := (pairing a a).re

theorem evaluate_neg (a : Section) (z : BallPoint) :
    NativeHyperbolicSectionCarrier.evaluate (NativeHyperbolicSectionCarrier.neg a) z = -NativeHyperbolicSectionCarrier.evaluate a z := by
  rw [NativeHyperbolicSectionCarrier.neg,NativeHyperbolicSectionCarrier.evaluate_scale]
  grind

theorem evaluate_diff (a b : Section) (z : BallPoint) :
    NativeHyperbolicSectionCarrier.evaluate (diff a b) z = NativeHyperbolicSectionCarrier.evaluate a z-NativeHyperbolicSectionCarrier.evaluate b z := by
  rw [diff,NativeHyperbolicSectionCarrier.evaluate_add,evaluate_neg]
  grind

theorem diff_self (a : Section) : diff a a=NativeHyperbolicSectionCarrier.zero := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  rw [evaluate_diff,NativeHyperbolicSectionCarrier.evaluate_zero]
  grind

theorem diff_zero (a : Section) : diff a NativeHyperbolicSectionCarrier.zero=a := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  rw [evaluate_diff,NativeHyperbolicSectionCarrier.evaluate_zero]
  grind

theorem diff_eq_zero_iff (a b : Section) : diff a b=NativeHyperbolicSectionCarrier.zero ↔ a=b := by
  constructor
  · intro h
    apply NativeHyperbolicSectionCarrier.evaluate_injective
    funext z
    have he := congrArg (fun a => NativeHyperbolicSectionCarrier.evaluate a z) h
    rw [evaluate_diff,NativeHyperbolicSectionCarrier.evaluate_zero] at he
    grind
  · intro h
    subst b
    exact diff_self a

theorem diff_reverse (a b : Section) : diff a b=NativeHyperbolicSectionCarrier.neg (diff b a) := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  simp only [evaluate_diff,evaluate_neg]
  grind

theorem diff_chain (a b c : Section) : diff a c=NativeHyperbolicSectionCarrier.add (diff a b) (diff b c) := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  simp only [evaluate_diff,NativeHyperbolicSectionCarrier.evaluate_add]
  grind

theorem diff_add (a b c d : Section) :
    diff (NativeHyperbolicSectionCarrier.add a b) (NativeHyperbolicSectionCarrier.add c d)=NativeHyperbolicSectionCarrier.add (diff a c) (diff b d) := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  simp only [evaluate_diff,NativeHyperbolicSectionCarrier.evaluate_add]
  grind

theorem diff_scale (s : Scalar) (a b : Section) :
    diff (NativeHyperbolicSectionCarrier.scale s a) (NativeHyperbolicSectionCarrier.scale s b)=NativeHyperbolicSectionCarrier.scale s (diff a b) := by
  apply NativeHyperbolicSectionCarrier.evaluate_injective
  funext z
  simp only [evaluate_diff,NativeHyperbolicSectionCarrier.evaluate_scale]
  grind

theorem pairing_neg_left (a b : Section) : pairing (NativeHyperbolicSectionCarrier.neg a) b = -pairing a b := by
  rw [NativeHyperbolicSectionCarrier.neg,NativeHyperbolicSectionPairing.pairing_scale_left]
  have h : NativeGaussianScalarAlgebra.star (-1 : Scalar)= -1 := by
    rw [NativeGaussianScalarAlgebra.star_neg,NativeGaussianScalarAlgebra.star_one]
  rw [h]
  grind

theorem pairing_neg_right (a b : Section) : pairing a (NativeHyperbolicSectionCarrier.neg b) = -pairing a b := by
  rw [NativeHyperbolicSectionCarrier.neg,NativeHyperbolicSectionPairing.pairing_scale_right]
  grind

theorem pairing_diff_left (a b c : Section) :
    pairing (diff a b) c = pairing a c-pairing b c := by
  rw [diff,NativeHyperbolicSectionPairing.pairing_add_left,pairing_neg_left]
  grind

theorem pairing_diff_right (a b c : Section) :
    pairing a (diff b c) = pairing a b-pairing a c := by
  rw [diff,NativeHyperbolicSectionPairing.pairing_add_right,pairing_neg_right]
  grind

theorem pairing_self (a : Section) : pairing a a=ofRat (energy a) := by
  obtain ⟨e,_,he⟩ := NativeHyperbolicSectionPairing.pairing_positive a
  have hr := congrArg Scalar.re he
  change energy a=e at hr
  rw [hr]
  exact he

theorem energy_nonneg (a : Section) : 0 ≤ energy a := by
  obtain ⟨e,he,ha⟩ := NativeHyperbolicSectionPairing.pairing_positive a
  have hr := congrArg Scalar.re ha
  change energy a=e at hr
  rw [hr]
  exact he

theorem energy_zero : energy NativeHyperbolicSectionCarrier.zero=0 := by
  unfold energy
  rw [NativeHyperbolicSectionPairing.pairing_zero_left]
  rfl

theorem energy_zero_iff (a : Section) : energy a=0 ↔ a=NativeHyperbolicSectionCarrier.zero := by
  constructor
  · intro h
    apply NativeHyperbolicSectionPositive.positive_definite
    rw [pairing_self,h]
    rfl
  · intro h
    rw [h,energy_zero]

theorem energy_neg (a : Section) : energy (NativeHyperbolicSectionCarrier.neg a)=energy a := by
  unfold energy
  rw [pairing_neg_left,pairing_neg_right]
  have h : -(-pairing a a)=pairing a a := by grind
  rw [h]

theorem energy_reverse (a b : Section) : energy (diff a b)=energy (diff b a) := by
  rw [diff_reverse,energy_neg]

theorem energy_scale (s : Scalar) (a : Section) :
    energy (NativeHyperbolicSectionCarrier.scale s a)=norm s*energy a := by
  unfold energy
  rw [NativeHyperbolicSectionPairing.pairing_scale_left,
    NativeHyperbolicSectionPairing.pairing_scale_right,pairing_self]
  change (NativeGaussianRational.star s*(s*ofRat (energy a))).re=norm s*energy a
  simp only [NativeGaussianRational.star,NativeGaussianRational.norm,
    NativeGaussianRational.ofRat,NativeGaussianRational.instMul,
    NativeGaussianRational.mul]
  grind

theorem energy_parallelogram (a b : Section) :
    energy (NativeHyperbolicSectionCarrier.add a b)+energy (diff a b)=2*(energy a+energy b) := by
  unfold energy
  simp only [NativeHyperbolicSectionPairing.pairing_add_left,
    NativeHyperbolicSectionPairing.pairing_add_right,pairing_diff_left,pairing_diff_right]
  change ((pairing a a+pairing a b)+(pairing b a+pairing b b)).re+
    ((pairing a a-pairing a b)-(pairing b a-pairing b b)).re=
      2*((pairing a a).re+(pairing b b).re)
  simp only [NativeGaussianRational.instAdd,NativeGaussianRational.add,
    NativeGaussianRational.instSub,NativeGaussianRational.sub,
    NativeGaussianRational.neg]
  grind

theorem energy_add_le (a b : Section) :
    energy (NativeHyperbolicSectionCarrier.add a b) ≤ 2*(energy a+energy b) := by
  have h := energy_parallelogram a b
  have hn := energy_nonneg (diff a b)
  grind

theorem energy_triangle (a b c : Section) :
    energy (diff a c) ≤ 2*(energy (diff a b)+energy (diff b c)) := by
  rw [diff_chain a b c]
  exact energy_add_le _ _

theorem evaluation_energy_bound (a : Section) (z : BallPoint) :
    norm (NativeHyperbolicSectionCarrier.evaluate a z) ≤ energy (NativeHyperbolicSectionCarrier.coherent z)*energy a := by
  have h := NativeHyperbolicSectionPositive.evaluation_bound a z
  rw [← NativeHyperbolicSectionPairing.kernel_gram z z] at h
  exact h

theorem pairing_energy_bound (a b : Section) :
    norm (pairing a b) ≤ energy a*energy b :=
  NativeHyperbolicSectionPositive.cauchy_schwarz a b

end Concise.NativeSectionCauchy
