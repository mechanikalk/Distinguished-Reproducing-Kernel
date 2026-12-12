import FloorArithmeticDetection
import FloorSplitPrimes

noncomputable section
namespace CompactDualSpectrum.FloorIteration

/-- Any actual Gaussian strip zero detected by the weight forces arbitrarily
late excursions in the original split-prime sum for every exponent strictly
between one half and its real part. The sign of an excursion is unrestricted. -/
theorem gaussian_zero_forces_late_split_excursion {W : ℝ → ℝ} (hc : Continuous W)
    {B : ℝ} (hB : 0 ≤ B) (hW : ∀ t, 0 ≤ W t ∧ W t ≤ B)
    (hs : Function.support W ⊆ Set.Ioc (1/2) 2)
    {ρ : ℂ} (hρ : GaussianStripZero ρ) {α : ℝ} (hhalf : 1/2 < α) (hα : α < ρ.re)
    (hne : mellin (fun t ↦ (W t : ℂ)) ρ ≠ 0) (C X : ℝ) :
    ∃ x : ℝ, max 4 X < x ∧ C*x^α < |splitDifference W x| := by
  let ε := α - 1/2
  have hε : 0 < ε := sub_pos.mpr hhalf
  let K := 16*B*(4:ℝ)^ε / ε
  have hsc : Function.support (fun t ↦ (W t : ℂ)) ⊆ Set.Icc (1/2) 2 := by
    intro t ht
    obtain ⟨hl, hh⟩ := hs (Complex.ofReal_ne_zero.mp ht)
    exact ⟨hl.le, hh⟩
  obtain ⟨x, hx, hlarge⟩ := gaussian_zero_forces_late_excursion
    (Complex.continuous_ofReal.comp hc) (by norm_num : (0 : ℝ) < 1/2)
    (by norm_num : (0 : ℝ) < 2) hsc hρ hα hne (C+K) X
  have hx4 := (le_max_left 4 X).trans_lt hx
  have hx0 : 0 < x := by linarith
  have herr := gaussian_sub_split_norm_le W hB hW hs hx4.le
  have hlog := Real.log_le_rpow_div (show 0 ≤ 4*x by positivity) hε
  have hpow : Real.sqrt x * x^ε = x^α := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    congr 1
    dsimp [ε]
    ring
  have herror : ‖gaussianDifference (fun t ↦ (W t : ℂ)) x - (splitDifference W x : ℂ)‖ ≤ K*x^α := by
    refine herr.trans ?_
    calc
      _ ≤ 16*B*Real.sqrt x*((4*x)^ε/ε) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (16*B*(4:ℝ)^ε/ε)*(Real.sqrt x * x^ε) := by
        rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hx0.le]
        ring
      _ = _ := by rw [hpow]
  have hnorm := norm_le_norm_sub_add (gaussianDifference (fun t ↦ (W t : ℂ)) x) (splitDifference W x : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm
  change (C+K)*x^α < ‖gaussianDifference (fun t ↦ (W t : ℂ)) x‖ at hlarge
  rw [add_mul] at hlarge
  exact ⟨x, hx, by linarith only [hlarge, herror, hnorm]⟩

end CompactDualSpectrum.FloorIteration
#print axioms CompactDualSpectrum.FloorIteration.gaussian_zero_forces_late_split_excursion
