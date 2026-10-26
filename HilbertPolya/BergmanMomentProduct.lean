import HilbertPolya.CasimirBoundaryResidual

/-!
Finite radial moments of the formal Casimir response and their exact product.

The name records the proposed application, but the weight `1 / (n + 2)` here
is the polynomial moment for `y dy` on `[0,1]`, half the normalized compact
radial-volume density `2 y dy`. In the noncompact signed coordinate, `y` is
negative; its invariant volume and its section measure require their own
coordinate transformations. No identification with either noncompact measure,
infinite integral, arithmetic function, or spectral admission is made here.
-/

noncomputable section
namespace HilbertPolya.BergmanMomentProduct

open PowerSeries Finset
open HilbertPolya.ResponseJet HilbertPolya.CasimirBoundaryResidual

/-- The finite polynomial moment with weights `1 / (n + 2)`. -/
def bergmanMomentSum (mu : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ range (N + 1), radialCoefficient mu n / ((n : ℂ) + 2)

/-- The finite product supplied by the native coefficient recurrence. -/
def casimirMomentProduct (mu : ℂ) (N : ℕ) : ℂ :=
  ∏ k ∈ range N, (1 - mu / (((k : ℂ) + 1) * (k + 3)))

/-- The denominators correspond to rates `(k+2)/2`, beginning at rate one. -/
theorem denominator_scale_identity (k : ℕ) :
    ((k : ℂ) + 1) * (k + 3) = 4 * (((k : ℂ) + 2) / 2) ^ 2 - 1 := by
  ring

theorem neg_mu_mul_bergmanMomentSum (mu : ℂ) (N : ℕ) :
    -mu * bergmanMomentSum mu N =
      ((N : ℂ) + 1) * radialCoefficient mu (N + 1) := by
  have hsum := weighted_coefficient_sum mu (mk (radialCoefficient mu)) N
  have hzero : (∑ n ∈ range (N + 1),
      coeff n (residual mu (mk (radialCoefficient mu))) / ((n : ℂ) + 2)) = 0 := by
    apply sum_eq_zero
    intro n _
    have hc : coeff n (residual mu (mk (radialCoefficient mu))) = 0 := by
      rw [coeff_residual]
      simp only [coeff_mk]
      rw [radialCoefficient_recurrence]
      ring
    rw [hc, zero_div]
  rw [hzero] at hsum
  simp only [coeff_mk] at hsum
  unfold bergmanMomentSum
  linear_combination -hsum

theorem neg_mu_bergmanMomentSum_eq_product (mu : ℂ) (N : ℕ) :
    -mu * bergmanMomentSum mu N =
      (-mu / 2) * casimirMomentProduct mu N := by
  rw [neg_mu_mul_bergmanMomentSum, normalized_boundary_product]
  rfl

/-- The apparent division by the Casimir parameter has a removable zero case. -/
theorem bergmanMomentSum_zero (N : ℕ) : bergmanMomentSum 0 N = 1 / 2 := by
  unfold bergmanMomentSum
  rw [sum_eq_single 0]
  · simp [radialCoefficient]
  · intro n _ hn
    have hc := compact_coefficients_vanish 0 n (Nat.pos_of_ne_zero hn)
    simp only [Nat.cast_zero, zero_mul] at hc
    rw [hc, zero_div]
  · intro h
    exact False.elim (h (by simp))

theorem casimirMomentProduct_zero (N : ℕ) : casimirMomentProduct 0 N = 1 := by
  simp [casimirMomentProduct]

/-- Exact finite moment-product identity, including `mu = 0`. -/
theorem bergmanMomentSum_eq_half_product (mu : ℂ) (N : ℕ) :
    bergmanMomentSum mu N = (1 / 2 : ℂ) * casimirMomentProduct mu N := by
  by_cases hmu : mu = 0
  · simp [hmu, bergmanMomentSum_zero, casimirMomentProduct_zero]
  · apply mul_left_cancel₀ (neg_ne_zero.mpr hmu)
    calc
      -mu * bergmanMomentSum mu N = (-mu / 2) * casimirMomentProduct mu N :=
        neg_mu_bergmanMomentSum_eq_product mu N
      _ = -mu * ((1 / 2 : ℂ) * casimirMomentProduct mu N) := by ring

theorem radialResponse_bergmanMomentSum_eq_product (s : ℂ) (N : ℕ) :
    bergmanMomentSum (casimir s) N =
      (1 / 2 : ℂ) * casimirMomentProduct (casimir s) N :=
  bergmanMomentSum_eq_half_product (casimir s) N

private theorem denominator_ne_zero (k : ℕ) :
    ((k : ℂ) + 1) * (k + 3) ≠ 0 := by
  have h1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h3 : (k : ℂ) + 3 ≠ 0 := by
    exact_mod_cast (show k + 3 ≠ 0 by omega)
  exact mul_ne_zero h1 h3

theorem moment_factor_zero_iff (mu : ℂ) (k : ℕ) :
    1 - mu / (((k : ℂ) + 1) * (k + 3)) = 0 ↔
      mu = ((k : ℂ) + 1) * (k + 3) := by
  have hd := denominator_ne_zero k
  constructor
  · intro h
    apply (div_eq_one_iff_eq hd).mp
    linear_combination -h
  · intro h
    rw [h, div_self hd, sub_self]

/-- Finite moment-product zeros are precisely the positive compact values
`(k+1)(k+3)`, with the zero compact mode removed by the moment identity. -/
theorem casimirMomentProduct_zero_iff (mu : ℂ) (N : ℕ) :
    casimirMomentProduct mu N = 0 ↔
      ∃ k : ℕ, k < N ∧ mu = ((k : ℂ) + 1) * (k + 3) := by
  simp only [casimirMomentProduct, prod_eq_zero_iff, mem_range, moment_factor_zero_iff]

theorem bergmanMomentSum_zero_iff (mu : ℂ) (N : ℕ) :
    bergmanMomentSum mu N = 0 ↔
      ∃ k : ℕ, k < N ∧ mu = ((k : ℂ) + 1) * (k + 3) := by
  rw [bergmanMomentSum_eq_half_product]
  simp only [mul_eq_zero, show (1 / 2 : ℂ) ≠ 0 by norm_num, false_or]
  exact casimirMomentProduct_zero_iff mu N

theorem casimirMomentProduct_ofReal (mu : ℝ) (N : ℕ) :
    casimirMomentProduct (mu : ℂ) N =
      ((∏ k ∈ range N, (1 - mu / (((k : ℝ) + 1) * (k + 3)))) : ℝ) := by
  simp [casimirMomentProduct]

/-- For a negative real Casimir every factor is greater than one. Thus the
finite polynomial moment is real and at least one half, rather than zero. -/
theorem bergmanMomentSum_negative_real (mu : ℝ) (hmu : mu < 0) (N : ℕ) :
    (bergmanMomentSum (mu : ℂ) N).im = 0 ∧
      1 / 2 ≤ (bergmanMomentSum (mu : ℂ) N).re := by
  have hprod : (1 : ℝ) ≤ ∏ k ∈ range N,
      (1 - mu / (((k : ℝ) + 1) * (k + 3))) := by
    apply one_le_prod
    intro k _
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hd : 0 < ((k : ℝ) + 1) * (k + 3) := by positivity
    have hn : mu / (((k : ℝ) + 1) * (k + 3)) < 0 := div_neg_of_neg_of_pos hmu hd
    linarith
  rw [bergmanMomentSum_eq_half_product, casimirMomentProduct_ofReal]
  have heq : (1 / 2 : ℂ) *
      ((∏ k ∈ range N, (1 - mu / (((k : ℝ) + 1) * (k + 3)))) : ℝ) =
      (((∏ k ∈ range N, (1 - mu / (((k : ℝ) + 1) * (k + 3)))) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heq]
  simp only [Complex.ofReal_im, Complex.ofReal_re]
  constructor
  · trivial
  · linarith

theorem bergmanMomentSum_negative_ne_zero (mu : ℝ) (hmu : mu < 0) (N : ℕ) :
    bergmanMomentSum (mu : ℂ) N ≠ 0 := by
  intro h
  have hb := (bergmanMomentSum_negative_real mu hmu N).2
  rw [h] at hb
  norm_num at hb

theorem critical_line_moment_nonzero (s : ℂ) (hs : s.re = 1 / 2) (N : ℕ) :
    bergmanMomentSum (casimir s) N ≠ 0 := by
  have hc : casimir s = ((-1 - 4 * s.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;>
      simp [casimir, pow_two, Complex.mul_re, Complex.mul_im, hs] <;> ring
  rw [hc]
  apply bergmanMomentSum_negative_ne_zero
  nlinarith [sq_nonneg s.im]

end HilbertPolya.BergmanMomentProduct
