import HilbertPolya.DeformedNewtonCoefficients

/-!
The all-degree Newton/binomial correspondence for affine real stiffness.
The coefficient operator becomes bidiagonal in the binomial basis, giving an
exact finite product for every Newton coefficient. Positive stiffness gives
identification with the canonical recurrence; the explicit Hardy growth
conditions then give the finite endpoint critical-line result. No arithmetic
moment matching or infinite spectral identification is assumed or concluded.
The general low-degree coefficients are reused from DeformedNewtonCoefficients.
-/

noncomputable section
namespace HilbertPolya.DeformedBinomialBridge

open Finset
open HilbertPolya.ResponseJet
open HilbertPolya.CriticalLineEnergyNecessity
open HilbertPolya.CasimirFrameBalance
open HilbertPolya.AntipodalMetricTransfer
open HilbertPolya.ConjugateAntipodalTransfer
open HilbertPolya.NoncompactProjectorQuadratic
open HilbertPolya.NoncompactBoundaryZeros
open HilbertPolya.DualFaceBinomialBridge
open HilbertPolya.DualFaceBinomialInversion
open HilbertPolya.DeformedProjectorHardy

/-- The affine stiffness profile `s d = σ₀ + σ₁ * d`. -/
def affineStiffness (σ₀ σ₁ : ℝ) (d : ℕ) : ℝ :=
  σ₀ + σ₁ * (d : ℝ)

theorem affineStiffness_native (d : ℕ) :
    affineStiffness 3 1 d = (d : ℝ) + 3 := by
  unfold affineStiffness
  ring

theorem affineStiffness_hardy (σ₀ σ₁ : ℝ) (hσ₀ : 1 < σ₀) (hσ₁ : 1 ≤ σ₁) :
    1 < affineStiffness σ₀ σ₁ 0 ∧
      ∀ d, 1 ≤ affineStiffness σ₀ σ₁ (d + 1) - affineStiffness σ₀ σ₁ d := by
  refine ⟨by simpa [affineStiffness] using hσ₀, ?_⟩
  intro d
  unfold affineStiffness
  push_cast
  linarith

theorem affineStiffness_pos (σ₀ σ₁ : ℝ) (hσ₀ : 1 < σ₀) (hσ₁ : 1 ≤ σ₁) (d : ℕ) :
    0 < affineStiffness σ₀ σ₁ d := by
  obtain ⟨h0, hstep⟩ := affineStiffness_hardy σ₀ σ₁ hσ₀ hσ₁
  exact stiffness_pos (affineStiffness σ₀ σ₁) h0 hstep d

/-- Exact binomial three-term identity for the affine stiffness profile `σ₀ + σ₁ * d`,
generalizing `DualFaceBinomialBridge.choose_three_term_identity` (`σ₀ = 3, σ₁ = 1`). -/
theorem choose_affine_three_term_identity (σ₀ σ₁ : ℝ) (d k : ℕ) :
    ((d : ℂ) + 2) * (affineStiffness σ₀ σ₁ d : ℂ) * ((d + 1).choose (k + 1) : ℂ) -
      ((d : ℂ) * (affineStiffness σ₀ σ₁ (d - 1) : ℂ) +
        ((d : ℂ) + 2) * (affineStiffness σ₀ σ₁ d : ℂ)) * (d.choose (k + 1) : ℂ) +
      (d : ℂ) * (affineStiffness σ₀ σ₁ (d - 1) : ℂ) * ((d - 1).choose (k + 1) : ℂ) =
      ((k : ℂ) + 2) * (affineStiffness σ₀ σ₁ k : ℂ) * (d.choose k : ℂ) +
        ((k : ℂ) + 1) * ((k : ℂ) + 3) * (σ₁ : ℂ) * (d.choose (k + 1) : ℂ) := by
  cases d with
  | zero =>
    cases k with
    | zero =>
      simp [affineStiffness]
    | succ k =>
      simp [Nat.choose_eq_zero_of_lt (show 1 < k + 1 + 1 by omega)]
  | succ d =>
    have h₁ : ((d : ℂ) + 1) * (d.choose k : ℂ) =
        ((d + 1).choose (k + 1) : ℂ) * ((k : ℂ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq d k
    have h₂ : ((d : ℂ) + 2) * ((d + 1).choose k : ℂ) =
        ((d + 2).choose (k + 1) : ℂ) * ((k : ℂ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (d + 1) k
    have hp : ((d + 1).choose (k + 1) : ℂ) =
        (d.choose k : ℂ) + (d.choose (k + 1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' d k
    have hq : ((d + 2).choose (k + 1) : ℂ) =
        ((d + 1).choose k : ℂ) + ((d + 1).choose (k + 1) : ℂ) := by
      exact_mod_cast Nat.choose_succ_succ' (d + 1) k
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, affineStiffness,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_one]
    rw [hq] at h₂ ⊢
    linear_combination
      ((σ₀ : ℂ) + (σ₁ : ℂ) * ((d : ℂ) + (k : ℂ) + 3)) * h₂ -
        ((σ₀ : ℂ) + (σ₁ : ℂ) * (d : ℂ)) * h₁ -
        ((d : ℂ) + 1) * ((σ₀ : ℂ) + (σ₁ : ℂ) * (d : ℂ)) * hp

/-- Conjugating `deformedCoefficient (affineStiffness σ₀ σ₁)` by `binomialTransform`
yields a bidiagonal two-term operator on the Newton coefficients `b`. -/
theorem deformedCoefficient_affine_binomialTransform (σ₀ σ₁ : ℝ) (b : ℕ → ℂ) (d : ℕ) :
    deformedCoefficient (affineStiffness σ₀ σ₁) (binomialTransform b) d =
      binomialTransform (fun k =>
        (k : ℂ) * ((k : ℂ) + 2) * (σ₁ : ℂ) * b k +
          ((k : ℂ) + 2) * (affineStiffness σ₀ σ₁ k : ℂ) * b (k + 1)) d := by
  have hprev := binomialTransform_eq_sum b (d - 1) (d + 1) (by omega)
  have hcur := binomialTransform_eq_sum b d (d + 1) (by omega)
  unfold deformedCoefficient
  rw [hprev, hcur]
  unfold binomialTransform
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  rw [sum_range_succ']
  have hz : (d : ℂ) * (affineStiffness σ₀ σ₁ (d - 1) : ℂ) * ((d - 1).choose 0 : ℂ) * b 0 -
      ((d : ℂ) * (affineStiffness σ₀ σ₁ (d - 1) : ℂ) +
        ((d : ℂ) + 2) * (affineStiffness σ₀ σ₁ d : ℂ)) * (d.choose 0 : ℂ) * b 0 +
      ((d : ℂ) + 2) * (affineStiffness σ₀ σ₁ d : ℂ) * ((d + 1).choose 0 : ℂ) * b 0 = 0 := by
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  simp only [mul_assoc] at hz ⊢
  rw [hz, add_zero]
  have hshift :
      (∑ k ∈ range (d + 1),
        ((k : ℂ) + 1) * ((k : ℂ) + 3) * (σ₁ : ℂ) * (d.choose (k + 1) : ℂ) * b (k + 1)) =
      ∑ k ∈ range (d + 1),
        (k : ℂ) * ((k : ℂ) + 2) * (σ₁ : ℂ) * (d.choose k : ℂ) * b k := by
    have hh := sum_range_succ'
      (fun k => (k : ℂ) * ((k : ℂ) + 2) * (σ₁ : ℂ) * (d.choose k : ℂ) * b k) (d + 1)
    rw [sum_range_succ] at hh
    simp only [Nat.choose_eq_zero_of_lt (show d < d + 1 by omega),
      Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one] at hh
    convert hh.symm using 1
    congr 1
    ext k
    ring
  calc
    _ = (∑ k ∈ range (d + 1),
          ((k : ℂ) + 2) * (affineStiffness σ₀ σ₁ k : ℂ) * (d.choose k : ℂ) * b (k + 1)) +
        ∑ k ∈ range (d + 1),
          ((k : ℂ) + 1) * ((k : ℂ) + 3) * (σ₁ : ℂ) * (d.choose (k + 1) : ℂ) * b (k + 1) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      have hh := choose_affine_three_term_identity σ₀ σ₁ d k
      linear_combination b (k + 1) * hh
    _ = _ := by
      rw [hshift, ← sum_add_distrib]
      apply sum_congr rfl
      intro k _
      ring

/-- The two-term Newton recurrence for the affine stiffness profile `σ₀ + σ₁ * d`. -/
def affineNewtonCoeff (σ₀ σ₁ : ℝ) (μ : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    ((μ - (k : ℂ) * ((k : ℂ) + 2) * (σ₁ : ℂ)) * affineNewtonCoeff σ₀ σ₁ μ k) /
      (((k : ℂ) + 2) * (affineStiffness σ₀ σ₁ k : ℂ))

@[simp] theorem affineNewtonCoeff_zero (σ₀ σ₁ : ℝ) (μ : ℂ) :
    affineNewtonCoeff σ₀ σ₁ μ 0 = 1 := rfl

theorem affineNewtonCoeff_recurrence (σ₀ σ₁ : ℝ)
    (hpos : ∀ k, 0 < affineStiffness σ₀ σ₁ k) (μ : ℂ) (k : ℕ) :
    ((k : ℂ) + 2) * (affineStiffness σ₀ σ₁ k : ℂ) *
        affineNewtonCoeff σ₀ σ₁ μ (k + 1) =
      (μ - (k : ℂ) * ((k : ℂ) + 2) * (σ₁ : ℂ)) *
        affineNewtonCoeff σ₀ σ₁ μ k := by
  rw [affineNewtonCoeff]
  have hk2 : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (show k + 2 ≠ 0 by omega)
  have hs : (affineStiffness σ₀ σ₁ k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (hpos k))
  exact mul_div_cancel₀ _ (mul_ne_zero hk2 hs)

/-- Closed-form factored product for `affineNewtonCoeff σ₀ σ₁ μ (k + 1)`:
`b_{k+1}(μ) = (μ / (2 * σ₀)) * ∏_{j=0}^{k-1} ((μ - (j+1)*(j+3)*σ₁) / ((j+3)*(σ₀ + (j+1)*σ₁)))`. -/
theorem affineNewtonCoeff_succ_eq_product (σ₀ σ₁ : ℝ) (μ : ℂ) (k : ℕ) :
    affineNewtonCoeff σ₀ σ₁ μ (k + 1) =
      (μ / (2 * (σ₀ : ℂ))) *
        ∏ j ∈ range k,
          ((μ - ((j : ℂ) + 1) * ((j : ℂ) + 3) * (σ₁ : ℂ)) /
            (((j : ℂ) + 3) * (affineStiffness σ₀ σ₁ (j + 1) : ℂ))) := by
  induction k with
  | zero =>
    simp [affineNewtonCoeff, affineStiffness]
  | succ k ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih]
    simp only [affineNewtonCoeff, Nat.cast_add, Nat.cast_one]
    ring

/-- The product with its full factorial and stiffness normalization. This
identity also respects total division when an affine stiffness vanishes. -/
theorem affineNewtonCoeff_eq_factorial_product (σ₀ σ₁ : ℝ) (μ : ℂ) (k : ℕ) :
    affineNewtonCoeff σ₀ σ₁ μ k =
      (∏ j ∈ range k, (μ - (j : ℂ) * (j + 2) * (σ₁ : ℂ))) /
        (((k + 1).factorial : ℂ) *
          ∏ j ∈ range k, (affineStiffness σ₀ σ₁ j : ℂ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [affineNewtonCoeff, ih, prod_range_succ, prod_range_succ,
      Nat.factorial_succ (k + 1)]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- The positive-index form retains every normalization factor. -/
theorem affineNewtonCoeff_succ_eq_factorial_product (σ₀ σ₁ : ℝ) (μ : ℂ) (k : ℕ) :
    affineNewtonCoeff σ₀ σ₁ μ (k + 1) =
      (μ * ∏ j ∈ range k,
        (μ - ((j : ℂ) + 1) * (j + 3) * (σ₁ : ℂ))) /
        (((k + 2).factorial : ℂ) *
          ∏ j ∈ range (k + 1), (affineStiffness σ₀ σ₁ j : ℂ)) := by
  rw [affineNewtonCoeff_eq_factorial_product,
    prod_range_succ' (fun j => μ - (j : ℂ) * (j + 2) * (σ₁ : ℂ)) k]
  simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [mul_comm]
  congr 1
  apply prod_congr rfl
  intro j _
  ring

/-- Uniqueness of the normalized solution of `deformedCoefficient s v d = μ * v d`. -/
theorem deformedResponse_unique (s : ℕ → ℝ) (hs : ∀ d, 0 < s d)
    (μ : ℂ) (v : ℕ → ℂ) (h0 : v 0 = 1)
    (hrec : ∀ d, deformedCoefficient s v d = μ * v d) :
    v = deformedResponse s μ := by
  funext d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    cases d with
    | zero => simpa using h0
    | succ d =>
      have hd := ih d (by omega)
      have hp := ih (d - 1) (by omega)
      have hv := hrec d
      have hr := deformedResponse_recurrence s hs μ d
      unfold deformedCoefficient at hv hr
      rw [hd, hp] at hv
      have hh : ((d : ℂ) + 2) * (s d : ℂ) *
          (v (d + 1) - deformedResponse s μ (d + 1)) = 0 := by
        linear_combination hv - hr
      have hn : ((d : ℂ) + 2) * (s d : ℂ) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (by omega : d + 2 ≠ 0)
        · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (hs d))
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn)

/-- For any affine stiffness profile with `0 < σ₀ + σ₁ * k`, the deformed response
`deformedResponse (affineStiffness σ₀ σ₁) μ` is the exact binomial transform of
`affineNewtonCoeff σ₀ σ₁ μ`. -/
theorem deformedResponse_affine_eq_binomial_sum (σ₀ σ₁ : ℝ)
    (hpos : ∀ k, 0 < affineStiffness σ₀ σ₁ k) (μ : ℂ) (d : ℕ) :
    deformedResponse (affineStiffness σ₀ σ₁) μ d =
      ∑ k ∈ range (d + 1), (d.choose k : ℂ) * affineNewtonCoeff σ₀ σ₁ μ k := by
  have hseq : binomialTransform (affineNewtonCoeff σ₀ σ₁ μ) =
      deformedResponse (affineStiffness σ₀ σ₁) μ := by
    apply deformedResponse_unique (affineStiffness σ₀ σ₁) hpos μ
    · simp [binomialTransform]
    · intro n
      rw [deformedCoefficient_affine_binomialTransform]
      unfold binomialTransform
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      dsimp only
      rw [affineNewtonCoeff_recurrence σ₀ σ₁ hpos μ k]
      ring
  exact (congrFun hseq d).symm

/-- The constructed affine coefficients are the actual forward differences
of the canonical response, by invertibility of the binomial transform. -/
theorem deformedNewtonCoeff_affine_eq (σ₀ σ₁ : ℝ)
    (hpos : ∀ k, 0 < affineStiffness σ₀ σ₁ k) (μ : ℂ) (k : ℕ) :
    deformedNewtonCoeff (affineStiffness σ₀ σ₁) μ k =
      affineNewtonCoeff σ₀ σ₁ μ k := by
  have hseq : deformedResponse (affineStiffness σ₀ σ₁) μ =
      binomialTransform (affineNewtonCoeff σ₀ σ₁ μ) := by
    funext d
    exact deformedResponse_affine_eq_binomial_sum σ₀ σ₁ hpos μ d
  unfold deformedNewtonCoeff
  rw [hseq, forwardDifferences_binomialTransform]

/-- The two-term recurrence therefore holds for the decoded Newton
coefficients themselves. -/
theorem deformedNewtonCoeff_affine_recurrence (σ₀ σ₁ : ℝ)
    (hpos : ∀ k, 0 < affineStiffness σ₀ σ₁ k) (μ : ℂ) (k : ℕ) :
    ((k : ℂ) + 2) * (affineStiffness σ₀ σ₁ k : ℂ) *
        deformedNewtonCoeff (affineStiffness σ₀ σ₁) μ (k + 1) =
      (μ - (k : ℂ) * (k + 2) * (σ₁ : ℂ)) *
        deformedNewtonCoeff (affineStiffness σ₀ σ₁) μ k := by
  simp only [deformedNewtonCoeff_affine_eq σ₀ σ₁ hpos]
  exact affineNewtonCoeff_recurrence σ₀ σ₁ hpos μ k

/-- The all-degree product is a formula for the actual Newton coefficients. -/
theorem deformedNewtonCoeff_affine_succ_eq_product (σ₀ σ₁ : ℝ)
    (hpos : ∀ k, 0 < affineStiffness σ₀ σ₁ k) (μ : ℂ) (k : ℕ) :
    deformedNewtonCoeff (affineStiffness σ₀ σ₁) μ (k + 1) =
      (μ * ∏ j ∈ range k,
        (μ - ((j : ℂ) + 1) * (j + 3) * (σ₁ : ℂ))) /
        (((k + 2).factorial : ℂ) *
          ∏ j ∈ range (k + 1), (affineStiffness σ₀ σ₁ j : ℂ)) := by
  rw [deformedNewtonCoeff_affine_eq σ₀ σ₁ hpos]
  exact affineNewtonCoeff_succ_eq_factorial_product σ₀ σ₁ μ k

/-- The native affine values recover the existing scaled radial coefficients. -/
theorem affineNewtonCoeff_native (μ : ℂ) (k : ℕ) :
    affineNewtonCoeff 3 1 μ k = scaledRadialCoeff μ k := by
  rw [← deformedNewtonCoeff_affine_eq 3 1
    (affineStiffness_pos 3 1 (by norm_num) (by norm_num))]
  have hn : affineStiffness 3 1 = fun d : ℕ => (d : ℝ) + 3 :=
    funext affineStiffness_native
  rw [hn, deformedNewtonCoeff_native]

/-- Two-Parameter Affine Binomial Critical-Line Theorem:
For EVERY `σ₀ > 1` and `σ₁ ≥ 1`, and for EVERY `N : ℕ` and `z : ℂ`, any root of
the factored Newton binomial polynomial
`1 + ∑_{k=0}^N ((N+1).choose (k+1)) * affineNewtonCoeff σ₀ σ₁ (casimir z) (k+1) = 0`
lies strictly on the critical line `z.re = 1 / 2` with `z.im ≠ 0`,
admits a positive-definite energy metric, and balances the native 4-marker Gram matrix. -/
theorem critical_line_of_affine_binomial_zero (compact : Bool)
    (σ₀ σ₁ : ℝ) (hσ₀ : 1 < σ₀) (hσ₁ : 1 ≤ σ₁) (N : ℕ) (z : ℂ)
    (hzero : 1 + ∑ k ∈ range (N + 1),
        ((N + 1).choose (k + 1) : ℂ) *
          affineNewtonCoeff σ₀ σ₁ (casimir z) (k + 1) = 0) :
    z.re = 1 / 2 ∧ z.im ≠ 0 ∧
      AdmitsPositiveEnergy (casimir z) ∧
      nativePullbackGram compact z 2 2 = nativePullbackGram compact z 0 0 ∧
      parameterFrame (partnerParam z) = parameterFrame z ∧
      antipodalSwap * conjMatrix (parameterFrame z) =
        parameterFrame z * antipodalSwap := by
  have hpos := affineStiffness_pos σ₀ σ₁ hσ₀ hσ₁
  obtain ⟨hs0, hstep⟩ := affineStiffness_hardy σ₀ σ₁ hσ₀ hσ₁
  have hsum := deformedResponse_affine_eq_binomial_sum σ₀ σ₁ hpos (casimir z) (N + 1)
  rw [sum_range_succ', Nat.choose_zero_right, Nat.cast_one,
    affineNewtonCoeff_zero, one_mul] at hsum
  have hz : deformedResponse (affineStiffness σ₀ σ₁) (casimir z) (N + 1) = 0 := by
    rw [hsum]
    simpa only [add_comm] using hzero
  exact critical_line_of_deformedResponse_zero compact
    (affineStiffness σ₀ σ₁) hs0 hstep N z hz

end HilbertPolya.DeformedBinomialBridge
