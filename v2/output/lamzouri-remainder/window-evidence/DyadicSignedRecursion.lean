import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Finset
open scoped Topology

namespace CompactDualSpectrum

/-- A strictly interior frequency at each index suffices for the boundary
normalization. The real parts may approach the boundary without a uniform gap. -/
theorem normalized_exponential_sum_tendsto_zero {ι : Type*} (a z : ι → ℂ) (b : ℝ)
    (ha : Summable (fun i ↦ ‖a i‖)) (hz : ∀ i, (z i).re < b) :
    Tendsto (fun t : ℝ ↦ ∑' i, a i * Complex.exp ((z i - (b : ℂ)) * t))
      atTop (𝓝 0) := by
  let f := fun (t : ℝ) (i : ι) ↦ a i * Complex.exp ((z i - (b : ℂ)) * t)
  have hnorm (t : ℝ) (i : ι) : ‖f t i‖ = ‖a i‖ * Real.exp (((z i).re - b) * t) := by
    simp [f, Complex.norm_exp, Complex.mul_re]
  have hlim (i : ι) : Tendsto (fun t ↦ f t i) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [hnorm]
    have he := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr (hz i)))
    simpa [Function.comp_def] using he.const_mul ‖a i‖
  have hbound : ∀ᶠ t in (atTop : Filter ℝ), ∀ i, ‖f t i‖ ≤ ‖a i‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht i
    rw [hnorm]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz i).le) ht))
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ ↦ 0) ha hlim hbound
  simpa [f] using h

/-- A one-sided estimate on signed successive differences propagates the
normalization at infinity back to the starting value. -/
theorem one_sided_recursion_from_limit (u d : ℕ → ℝ) {I C q : ℝ}
    (hu : Tendsto u atTop (𝓝 I)) (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hd : ∀ j, u j - u (j + 1) = d j) (hb : ∀ j, d j ≤ C * q ^ j) :
    u 0 - I ≤ C / (1 - q) := by
  have hsum : HasSum (fun j : ℕ ↦ C * q ^ j) (C / (1 - q)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_lt_one hq₀ hq₁).mul_left C
  apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub hu) hsum.tendsto_sum_nat
  intro n
  change u 0 - u n ≤ ∑ j ∈ range n, C * q ^ j
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    linarith [hd n, hb n]

/-- At scale y the successive difference for u = S(y)/y is exactly
(2 S(y) - S(2 y))/(2 y). The numerator can have either sign. -/
theorem dyadic_signed_recursion (S : ℝ → ℝ) {x I C q : ℝ} (hx : 0 < x)
    (hu : Tendsto (fun j : ℕ ↦ S (2^j * x) / (2^j * x)) atTop (𝓝 I))
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hb : ∀ j : ℕ, (2 * S (2^j * x) - S (2^(j+1) * x)) / (2^(j+1) * x) ≤ C * q^j) :
    S x / x - I ≤ C / (1 - q) := by
  have h := one_sided_recursion_from_limit _ _ hu hq₀ hq₁ (fun j ↦ ?_) hb
  · simpa using h
  · change S ((2 : ℝ)^j * x) / (2^j * x) - S (2^(j+1) * x) / (2^(j+1) * x) = _
    rw [pow_succ]
    have hy : (2 : ℝ)^j ≠ 0 := by positivity
    field_simp [hy, hx.ne']

end CompactDualSpectrum

#print axioms CompactDualSpectrum.normalized_exponential_sum_tendsto_zero
#print axioms CompactDualSpectrum.one_sided_recursion_from_limit
#print axioms CompactDualSpectrum.dyadic_signed_recursion
