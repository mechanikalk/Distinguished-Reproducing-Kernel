import ManuscriptSmoothWindow
import CompletedCutoffDetection
import CompletedPrimePowerError
import SplitPrimeVariation

noncomputable section
open Set CompactDualHeight MeasureTheory
namespace CompactDualSpectrum.FloorIteration

/-- The actual two-scale real weight assigned to each split prime at frequency one. -/
def manuscriptDyadicWeight (u : ℝ) : ℝ := 2*manuscriptWindow u - manuscriptWindow (u/2)

theorem manuscript_split_sum (x : ℝ) :
    splitDifference manuscriptWindow x =
      ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, 2*Real.log p * manuscriptDyadicWeight (p/x) := by
  simp only [splitDifference, PrimeTorus.primeSum, manuscriptDyadicWeight, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [show (p : ℝ)/x/2 = p/(2*x) by ring]
  ring

/-- Even after the dyadic scales are paired at each individual prime, the
absolute weights of this specific packet exceed any square-root envelope. -/
theorem manuscript_prime_variation_not_sqrt :
    ¬ ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x →
      ∑ p ∈ PrimeTorus.splitPrimes ⌊4*x⌋₊, |PrimeTorus.primeWeight manuscriptWindow x p|
        ≤ C * Real.sqrt x := by
  apply PrimeTorus.split_prime_variation_not_sqrt _ manuscriptWindow_continuous manuscriptWindow_one_pos
  exact Function.notMem_support.mp fun h ↦ (lt_irrefl _ (manuscriptWindow_support h).1)

theorem manuscript_dyadic_mellin {s : ℂ} (hs : |(s-1/2).re| ≤ 1/2) :
    mellin (fun y ↦ (manuscriptDyadicWeight y : ℂ)) s =
      (2-(2:ℂ)^s) * boxResponse (s-1/2)^2 := by
  have hc := (Complex.continuous_ofReal.comp manuscriptWindow_continuous).continuousOn
    (s := Icc (1/2) 2)
  have hsup : Function.support (fun y ↦ (manuscriptWindow y : ℂ)) ⊆ Icc (1/2) 2 :=
    fun y hy ↦ Ioc_subset_Icc_self (manuscriptWindow_support (Complex.ofReal_ne_zero.mp hy))
  have h := (hasMellin_dyadic_weight (W := fun t ↦ (manuscriptWindow t : ℂ))
    (mellinConvergent_compact_window (by norm_num) hc hsup s)).2
  rw [manuscriptWindow_mellin s hs] at h
  simpa only [manuscriptDyadicWeight, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using h

/-- Exact cancellation of the constant prime-density main term. -/
theorem manuscript_dyadic_mass_zero :
    ∫ y : ℝ in Ioi 0, manuscriptDyadicWeight y = 0 := by
  have h := manuscript_dyadic_mellin (s := 1) (by norm_num)
  apply Complex.ofReal_injective
  simpa [mellin, integral_complex_ofReal] using h

/-- No zero in the open critical strip is erased by pairing the two dyadic weights. -/
theorem manuscript_dyadic_mellin_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin (fun y ↦ (manuscriptDyadicWeight y : ℂ)) s ≠ 0 := by
  have hs : |(s-1/2).re| ≤ 1/2 := by
    norm_num [Complex.sub_re, abs_le]
    constructor <;> linarith
  rw [manuscript_dyadic_mellin hs]
  apply mul_ne_zero _ (pow_ne_zero _ (boxResponse_ne_zero _ hs))
  apply sub_ne_zero.mpr
  intro he
  have hn := Complex.norm_cpow_eq_rpow_re_of_pos (x := (2:ℝ)) (by norm_num) s
  have hr := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) h1
  rw [Complex.ofReal_ofNat, ← he] at hn
  norm_num at hn hr
  linarith

/-- A single Gaussian zero right of the line forces arbitrarily late
violations of the bound on this fixed packet's split primes. -/
theorem manuscript_split_excursion {ρ : ℂ} (hz : GaussianStripZero ρ)
    (hρ : 1/2 < ρ.re) (C X : ℝ) :
    ∃ x : ℝ, max 4 X < x ∧ C * Real.sqrt x < |splitDifference manuscriptWindow x| := by
  obtain ⟨B,hB,hw⟩ := manuscriptWindow_bounded
  apply gaussian_zero_forces_late_split_sqrt_excursion manuscriptWindow_continuous hB hw
    manuscriptWindow_support hz hρ _ C X
  apply manuscriptWindow_mellin_ne_zero
  have hh := hz.2.1
  norm_num [Complex.sub_re, abs_le]
  constructor <;> linarith

/-- The proposed estimate for the physical packet implies the Riemann
hypothesis. Its sole hypothesis is an estimate on ordinary split primes. -/
theorem riemannHypothesis_of_manuscript_split_bound
    (h : ∃ C : ℝ, ∀ x : ℝ, 4 ≤ x → |splitDifference manuscriptWindow x| ≤ C * Real.sqrt x) :
    RiemannHypothesis := by
  obtain ⟨B,hB,hw⟩ := manuscriptWindow_bounded
  obtain ⟨C,hC⟩ := (gaussian_sqrt_bound_iff_split _ hB hw manuscriptWindow_support).mpr h
  have hs := manuscriptWindow_support.trans Ioc_subset_Icc_self
  apply riemannHypothesis_of_completed_cutoff_bound manuscriptWindow_continuous hs
  · intro s h0 h1 _
    apply manuscriptWindow_mellin_ne_zero
    norm_num [Complex.sub_re, abs_le]
    constructor <;> linarith
  · refine ⟨C,4,fun x hx ↦ ?_⟩
    obtain ⟨N,hN⟩ := exists_nat_gt (2*x)
    have hx4 : 4 < x := (le_max_left _ _).trans_lt hx
    refine ⟨N,hN,?_⟩
    simpa only [completedEulerCutoff, ← gaussian_difference_eq_finite_euler_window hs
      (show 2 < x by linarith) N hN] using hC x hx4.le

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_sum
#print axioms CompactDualSpectrum.FloorIteration.manuscript_prime_variation_not_sqrt
#print axioms CompactDualSpectrum.FloorIteration.manuscript_dyadic_mellin
#print axioms CompactDualSpectrum.FloorIteration.manuscript_dyadic_mass_zero
#print axioms CompactDualSpectrum.FloorIteration.manuscript_dyadic_mellin_ne_zero
#print axioms CompactDualSpectrum.FloorIteration.manuscript_split_excursion
#print axioms CompactDualSpectrum.FloorIteration.riemannHypothesis_of_manuscript_split_bound
