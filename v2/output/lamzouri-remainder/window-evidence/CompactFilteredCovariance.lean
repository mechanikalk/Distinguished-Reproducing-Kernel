import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Filter
open scoped Topology InnerProductSpace
noncomputable section
namespace CompactDualSpectrum

/-- The adjacent-scale filter applied to two unitary covariances is a
single matrix coefficient of the same compact action. Its square bound
uses the measured one-step covariance at log 2. -/
theorem compact_filtered_covariance_sq_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) (U V : E →ₗᵢ[ℂ] E) :
    ‖2 * ⟪v, V v⟫_ℂ - (Real.sqrt 2 : ℂ) * ⟪v, V (U v)⟫_ℂ‖^2 ≤
      ‖v‖^2 * (6 * ‖v‖^2 - 4 * Real.sqrt 2 * (⟪v,U v⟫_ℂ).re) := by
  let w := (2 : ℂ) • v - (Real.sqrt 2 : ℂ) • U v
  have he : 2 * ⟪v, V v⟫_ℂ - (Real.sqrt 2 : ℂ) * ⟪v, V (U v)⟫_ℂ =
      ⟪v, V w⟫_ℂ := by
    simp only [w, V.map_sub, V.map_smul, inner_sub_right, inner_smul_right]
  have he2 : ‖w‖^2 = 6 * ‖v‖^2 - 4 * Real.sqrt 2 * (⟪v,U v⟫_ℂ).re := by
    rw [show w = (2 : ℂ) • v - (Real.sqrt 2 : ℂ) • U v from rfl, norm_sub_sq (𝕜 := ℂ)]
    simp only [norm_smul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), U.norm_map, inner_smul_left, inner_smul_right,
      map_ofNat, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    norm_num [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [he, ← he2, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using norm_inner_le_norm v (V w)) _

/-- Finite reconstruction for a dyadic filtered difference. Its last term
makes explicit which boundary data a finite matched segment supplies. -/
theorem geometric_filter_reconstruction (f : ℕ → ℂ) (q : ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range N, q^j * (f j - q * f (j+1))) =
      f 0 - q^N * f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- A filtered match at every step identifies the original two covariances
as soon as their normalized boundary discrepancy tends to zero. -/
theorem eq_of_geometric_filter_match (f g : ℕ → ℂ) (q : ℂ)
    (hb : Tendsto (fun n : ℕ ↦ q^n * (f n - g n)) atTop (𝓝 0))
    (hm : ∀ n, f n - q*f (n+1) = g n - q*g (n+1)) : f 0 = g 0 := by
  have h (n : ℕ) : f 0 - g 0 = q^n * (f n - g n) := by
    have id := geometric_filter_reconstruction (fun k ↦ f k - g k) q n
    have hz (k : ℕ) : (f k - g k) - q * (f (k+1)-g (k+1)) = 0 := by
      linear_combination hm k
    simp only [hz, mul_zero, Finset.sum_const_zero] at id
    linear_combination -id
  have hi : Tendsto (fun _ : ℕ ↦ f 0 - g 0) atTop (𝓝 0) :=
    hb.congr fun n ↦ (h n).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hi)

end CompactDualSpectrum
#print axioms CompactDualSpectrum.compact_filtered_covariance_sq_bound
#print axioms CompactDualSpectrum.geometric_filter_reconstruction
#print axioms CompactDualSpectrum.eq_of_geometric_filter_match
