import NativeCauchyComplexLimits
import Mathlib.Analysis.SpecificLimits.Basic

/-! Legacy comparison: the independently constructed Gaussian Cauchy quotient
is bijective with the entire original complex carrier, with its actual field
and conjugation operations preserved. Mathlib is used only in this comparison;
this does not prove primitive-datum selection or native proof membership. -/
noncomputable section
set_option maxHeartbeats 0
namespace Concise.NativeCauchyComplexEquivalence
open Filter
open scoped Topology
open NativeCauchyScalars (CompletedScalar Sequence ofSequence embed)
open NativeGaussianComplexBridge (toComplex)
open NativeCauchyComplexLimits (Gaussian limit)

def readout : CompletedScalar → ℂ := Quotient.lift limit
  (fun a b h => (NativeCauchyComplexLimits.limit_eq_iff a b).mpr h)

theorem readout_ofSequence (a : Sequence) : readout (ofSequence a)=limit a := rfl

theorem readout_embed (a : Gaussian) : readout (embed a)=toComplex a :=
  NativeCauchyComplexLimits.limit_constant a

theorem readout_injective : Function.Injective readout := by
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro a b h
  exact (NativeCauchyScalars.ofSequence_eq_iff a b).mpr
    ((NativeCauchyComplexLimits.limit_eq_iff a b).mp h)

theorem gaussian_approximation (z : ℂ) (epsilon : ℝ) (he : 0<epsilon) :
    ∃ a : Gaussian, dist (toComplex a) z<epsilon := by
  obtain ⟨r,hr0,hr1⟩ := exists_rat_btwn (show z.re-epsilon/4<z.re+epsilon/4 by linarith)
  obtain ⟨s,hs0,hs1⟩ := exists_rat_btwn (show z.im-epsilon/4<z.im+epsilon/4 by linarith)
  refine ⟨⟨r,s⟩,?_⟩
  have hr : |(r : ℝ)-z.re|<epsilon/4 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have hs : |(s : ℝ)-z.im|<epsilon/4 := abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  change |(r : ℝ)-z.re|+|(s : ℝ)-z.im|<epsilon
  linarith

def approximate (z : ℂ) (n : Nat) : Gaussian :=
  Classical.choose (gaussian_approximation z (1/((n : ℝ)+1)) (by positivity))

theorem approximate_close (z : ℂ) (n : Nat) :
    dist (toComplex (approximate z n)) z<1/((n : ℝ)+1) :=
  Classical.choose_spec (gaussian_approximation z (1/((n : ℝ)+1)) (by positivity))

theorem approximate_tends (z : ℂ) : Tendsto (fun n => toComplex (approximate z n)) atTop (𝓝 z) := by
  apply Metric.tendsto_atTop.mpr
  intro epsilon he
  have ht : Tendsto (fun n : Nat => (1 : ℝ)/((n : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
  exact ⟨N,fun n hn => lt_trans (approximate_close z n) (hN n hn)⟩

def representative (z : ℂ) : Sequence :=
  ⟨approximate z,(NativeCauchyComplexLimits.rational_cauchy_iff _).mpr
    (approximate_tends z).cauchySeq⟩

def fromComplex (z : ℂ) : CompletedScalar := ofSequence (representative z)

theorem readout_fromComplex (z : ℂ) : readout (fromComplex z)=z :=
  tendsto_nhds_unique (NativeCauchyComplexLimits.tendsto_limit (representative z)) (approximate_tends z)

theorem fromComplex_readout (a : CompletedScalar) : fromComplex (readout a)=a :=
  readout_injective (readout_fromComplex (readout a))

theorem readout_surjective : Function.Surjective readout := fun z => ⟨fromComplex z,readout_fromComplex z⟩

def equivalence : CompletedScalar ≃ ℂ where
  toFun := readout
  invFun := fromComplex
  left_inv := fromComplex_readout
  right_inv := readout_fromComplex

theorem readout_zero : readout (0 : CompletedScalar)=0 :=
  (readout_embed (0 : Gaussian)).trans NativeCauchyComplexLimits.read_zero

theorem readout_one : readout (1 : CompletedScalar)=1 :=
  (readout_embed (1 : Gaussian)).trans NativeCauchyComplexLimits.read_one

theorem readout_add (a b : CompletedScalar) : readout (a+b)=readout a+readout b :=
  Quotient.inductionOn₂ a b (fun a b => NativeCauchyComplexLimits.limit_add a b)

theorem readout_neg (a : CompletedScalar) : readout (-a)= -readout a :=
  Quotient.inductionOn a (fun a => NativeCauchyComplexLimits.limit_neg a)

theorem readout_mul (a b : CompletedScalar) : readout (a*b)=readout a*readout b :=
  Quotient.inductionOn₂ a b (fun a b => NativeCauchyComplexLimits.limit_mul a b)

theorem readout_star (a : CompletedScalar) : readout (NativeCauchyScalars.star a)=star (readout a) :=
  Quotient.inductionOn a (fun a => NativeCauchyComplexLimits.limit_star a)

theorem readout_inverse (a : CompletedScalar) : readout (a⁻¹)=(readout a)⁻¹ := by
  by_cases ha : a=0
  · subst a
    rw [show (0 : CompletedScalar)⁻¹=0 from NativeCauchyScalarInverse.inverse_zero,readout_zero,inv_zero]
  · have hr : readout a ≠ 0 := fun h => ha (readout_injective (h.trans readout_zero.symm))
    apply mul_left_cancel₀ hr
    rw [← readout_mul]
    have hi : a*a⁻¹=1 := NativeCauchyScalarInverse.mul_inverse_cancel a ha
    rw [hi,readout_one,mul_inv_cancel₀ hr]

end Concise.NativeCauchyComplexEquivalence
