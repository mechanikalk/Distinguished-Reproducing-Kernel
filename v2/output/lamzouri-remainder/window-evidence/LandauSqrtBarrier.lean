import LandauMellinMoments
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section

open MeasureTheory Filter Set Asymptotics
open scoped Asymptotics

namespace CompactDualSpectrum.FloorIteration

/-- The transform of the square-root barrier above any positive cutoff. -/
theorem landau_sqrt_mellin_tail {A : ℝ} (hA : 0 < A) {z : ℂ} (hz : z.re < -1/2) :
    (∫ t in Ici A, (t : ℂ)^(z-1) * (Real.sqrt t : ℂ)) =
      -(A : ℂ)^(z+1/2) / (z+1/2) := by
  rw [integral_Ici_eq_integral_Ioi]
  have he : (∫ t in Ioi A, (t : ℂ)^(z-1) * (Real.sqrt t : ℂ)) =
      ∫ t : ℝ in Ioi A, (t : ℂ)^(z-1/2) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht0 : 0 < t := hA.trans ht
    dsimp only
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow ht0.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
    congr 1
    push_cast
    ring
  rw [he,integral_Ioi_cpow_of_lt _ hA]
  · rw [show z-1/2+1 = z+1/2 by ring]
  · norm_num [Complex.sub_re]
    linarith

/-- Subtracting the square-root barrier preserves continuity on the tail. -/
theorem landau_sqrt_barrier_continuousOn {H : ℝ → ℝ} (hc : ContinuousOn H (Ici 1)) (d ε : ℝ) :
    ContinuousOn (fun t : ℝ ↦ d * H t - ε * Real.sqrt t) (Ici 1) :=
  (continuousOn_const.mul hc).sub (continuousOn_const.mul Real.continuous_sqrt.continuousOn)

private theorem sqrt_linear_bound : Real.sqrt =O[atTop] fun t : ℝ ↦ t := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (zero_le_one.trans ht),one_mul]
  rw [Real.sqrt_le_iff]
  exact ⟨zero_le_one.trans ht, by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (zero_le_one.trans ht)]⟩

/-- The signed density error with the square-root barrier still has linear growth. -/
theorem landau_sqrt_barrier_isBigO {H : ℝ → ℝ} (hH : H =O[atTop] fun t : ℝ ↦ t) (d ε : ℝ) :
    (fun t : ℝ ↦ d * H t - ε * Real.sqrt t) =O[atTop] (fun t : ℝ ↦ t) :=
  (hH.const_mul_left d).sub (sqrt_linear_bound.const_mul_left ε)

/-- On the initial convergence half-plane, subtracting `ε √t` from `d H(t)`
adds the rational term `ε / (z + 1/2)` to the transformed expression. -/
theorem landau_sqrt_barrier_mellin {H : ℝ → ℝ} (hc : ContinuousOn H (Ici 1))
    (hH : H =O[atTop] fun t : ℝ ↦ t) (d ε : ℝ) {z : ℂ} (hz : z.re < -1) :
    (∫ t in Ici (1:ℝ), (t:ℂ)^(z-1) * ((d * H t - ε * Real.sqrt t : ℝ):ℂ)) =
      (d:ℂ) * (∫ t in Ici (1:ℝ), (t:ℂ)^(z-1) * (H t:ℂ)) + (ε:ℂ)/(z+1/2) := by
  have h₁ := landau_mellin_tail_integrable (A:=1) le_rfl hc hH hz
  have h₂ := landau_mellin_tail_integrable (A:=1) le_rfl Real.continuous_sqrt.continuousOn sqrt_linear_bound hz
  have he (t : ℝ) : (t:ℂ)^(z-1) * ((d * H t - ε * Real.sqrt t : ℝ):ℂ) =
      (d:ℂ) * ((t:ℂ)^(z-1) * (H t : ℂ)) - (ε:ℂ) * ((t:ℂ)^(z-1) * (Real.sqrt t:ℂ)) := by
    push_cast
    ring
  simp_rw [he]
  rw [integral_sub (h₁.const_mul _) (h₂.const_mul _)]
  erw [MeasureTheory.integral_const_mul (d:ℂ),MeasureTheory.integral_const_mul (ε:ℂ)]
  erw [landau_sqrt_mellin_tail zero_lt_one (by linarith : z.re < -1/2)]
  push_cast
  rw [Complex.one_cpow]
  ring_nf
  rfl

end CompactDualSpectrum.FloorIteration

#print axioms CompactDualSpectrum.FloorIteration.landau_sqrt_mellin_tail
#print axioms CompactDualSpectrum.FloorIteration.landau_sqrt_barrier_continuousOn
#print axioms CompactDualSpectrum.FloorIteration.landau_sqrt_barrier_isBigO
#print axioms CompactDualSpectrum.FloorIteration.landau_sqrt_barrier_mellin
