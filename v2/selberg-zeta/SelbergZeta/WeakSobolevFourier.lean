import SelbergZeta.WeakSobolevBootstrap
import SelbergZeta.RellichWeakH1
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Finite weak Sobolev orders imply polynomial Fourier moments. In two
real dimensions, two further L² moments give each required L¹ moment. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory FourierTransform
open scoped SchwartzMap LineDeriv

namespace SelbergZeta

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem weakSobolev_fourier_moment (n : ℕ) (u : Lp ℂ 2 (volume : Measure E))
    (hu : WeakSobolev n (u : 𝓢'(E, ℂ))) :
    MemLp (fun x : E ↦ (‖x‖ ^ n : ℂ) * (𝓕 u : Lp ℂ 2 volume) x) 2 volume := by
  induction n generalizing u with
  | zero => simpa only [pow_zero, one_mul] using Lp.memLp (𝓕 u : Lp ℂ 2 volume)
  | succ n ih =>
    let b := stdOrthonormalBasis ℝ E
    choose g hg using fun i ↦ (hu.2 (b i)).l2
    have hm (i) : MemLp (fun x : E ↦ (‖x‖ ^ n : ℂ) * (𝓕 (g i) : Lp ℂ 2 volume) x) 2 volume :=
      ih (g i) (by simpa only [hg i] using hu.2 (b i))
    have hs := memLp_finset_sum Finset.univ (fun i _ ↦ (hm i).norm)
    apply hs.mono' (((by fun_prop : Continuous (fun x : E ↦ (‖x‖ ^ (n + 1) : ℂ))).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (𝓕 u : Lp ℂ 2 volume)))
    filter_upwards [ae_all_iff.mpr (fun i ↦ weakDerivative_fourier_bound u (g i) (b i) (hg i).symm)] with x hx
    simp only [Pi.mul_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg x)]
    calc
      ‖x‖ ^ (n + 1) * ‖(𝓕 u : Lp ℂ 2 volume) x‖ =
          ‖x‖ ^ n * (‖x‖ * ‖(𝓕 u : Lp ℂ 2 volume) x‖) := by rw [pow_succ]; ring
      _ ≤ ‖x‖ ^ n * ((∑ i, ‖inner ℝ x (b i)‖) * ‖(𝓕 u : Lp ℂ 2 volume) x‖) := by
        gcongr
        exact orthonormalBasis_norm_le_sum b x
      _ = ∑ i, ‖x‖ ^ n * (‖inner ℝ x (b i)‖ * ‖(𝓕 u : Lp ℂ 2 volume) x‖) := by
        rw [Finset.sum_mul, Finset.mul_sum]
      _ ≤ _ := Finset.sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hx i) (by positivity))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem inverseQuadratic_memLp :
    MemLp (fun z : ℂ ↦ (1 + ‖z‖ ^ 2)⁻¹) 2 volume := by
  have hc : Continuous (fun z : ℂ ↦ (1 + ‖z‖ ^ 2 : ℝ)⁻¹) :=
    (continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun z ↦ ne_of_gt (by positivity : 0 < (1 : ℝ) + ‖z‖ ^ 2))
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have h := integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4) (by norm_num [Complex.finrank_real_complex])
  convert h using 1
  funext z
  norm_num [Real.rpow_neg, Real.rpow_natCast, inv_pow]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Two additional Fourier L² moments suffice for the L¹ moment used to
construct a classical derivative by Fourier inversion. -/
theorem fourier_moment_integrable (w : Lp ℂ 2 (volume : Measure ℂ)) (n : ℕ)
    (hn : MemLp (fun z : ℂ ↦ (‖z‖ ^ n : ℂ) * w z) 2 volume)
    (hn2 : MemLp (fun z : ℂ ↦ (‖z‖ ^ (n + 2) : ℂ) * w z) 2 volume) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ n * ‖w z‖) := by
  have hn' : MemLp (fun z : ℂ ↦ ‖z‖ ^ n * ‖w z‖) 2 volume := by
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hn.norm
  have hn2' : MemLp (fun z : ℂ ↦ ‖z‖ ^ (n + 2) * ‖w z‖) 2 volume := by
    simpa only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hn2.norm
  have hi := inverseQuadratic_memLp.integrable_mul (hn'.add hn2')
  convert hi using 1
  funext z
  dsimp only [Pi.mul_apply, Pi.add_apply]
  have hz : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  rw [pow_add]
  field_simp

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
theorem weakSobolev_all_fourier_moments (u : Lp ℂ 2 (volume : Measure ℂ))
    (hu : ∀ n : ℕ, WeakSobolev n (u : 𝓢'(ℂ, ℂ))) (n : ℕ) :
    Integrable (fun z : ℂ ↦ ‖z‖ ^ n * ‖(𝓕 u : Lp ℂ 2 volume) z‖) :=
  fourier_moment_integrable (𝓕 u) n (weakSobolev_fourier_moment n u (hu n))
    (weakSobolev_fourier_moment (n + 2) u (hu (n + 2)))

end SelbergZeta
